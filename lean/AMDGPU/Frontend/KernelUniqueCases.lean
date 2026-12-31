import AMDGPU.Frontend.KernelBytesCases
import AMDGPU.Frontend.KernelSpec

/-! The bytes of a file determine the kernel that the statement describes. -/

namespace AMDGPU.Frontend

open Bytes

/-! ### ELF -/

theorem section_unique {file : File} {name : String} {kind flags other : Nat} {a b : Extent}
    (one : SectionIs file name kind flags a) (two : SectionIs file name kind other b) : a = b := by
  obtain ⟨_, _, only, _, _, address, offset, size⟩ := one
  obtain ⟨inside, named, _, _, _, address', offset', size'⟩ := two
  have same := only _ inside named
  rw [same] at address' offset' size'
  obtain ⟨_, _, _, _⟩ := a
  obtain ⟨_, _, _, _⟩ := b
  dsimp only at *
  subst same
  rw [← address, ← address', ← offset, ← offset', ← size, ← size']

theorem defined_unique {file : File} {table names owner : Extent} {name : String} {kind first second : Nat}
    (one : DefinedAt file table names owner name kind first)
    (two : DefinedAt file table names owner name kind second) : first = second := by
  obtain ⟨i, ⟨_, _, _, _, address, _⟩, _, only⟩ := one
  obtain ⟨j, ⟨positive, small, _, _, address', _⟩, named, _⟩ := two
  rw [← address, ← address', only j positive small named]

theorem end_unique {file : File} {table text : Extent} {address first second : Nat}
    (one : CodeEnds file table text address first) (two : CodeEnds file table text address second) :
    first = second := by
  obtain ⟨after, inside, made, least⟩ := one
  obtain ⟨after', inside', made', least'⟩ := two
  apply Nat.le_antisymm
  · rcases made' with rfl | ⟨index, is_⟩
    · exact inside
    · exact least index _ is_ after'
  · rcases made with rfl | ⟨index, is_⟩
    · exact inside'
    · exact least' index _ is_ after

theorem target_unique {file : File} {first second : TargetId} (one : TargetIs file first)
    (two : TargetIs file second) : first = second := by
  have same := one.symm.trans two
  obtain ⟨target, xnack, sramecc⟩ := first
  obtain ⟨target', xnack', sramecc'⟩ := second
  clear one two
  cases target <;> cases target' <;> rcases xnack with _ | _ | _ <;> rcases xnack' with _ | _ | _ <;>
    rcases sramecc with _ | _ | _ <;> rcases sramecc' with _ | _ | _ <;> first
      | rfl
      | (exfalso; revert same; decide)

/-! ### MessagePack -/

theorem text_unique {file : File} {offset count : Nat} {first second : String}
    (one : TextAt file offset count first) (two : TextAt file offset count second) : first = second := by
  obtain ⟨length, each⟩ := one
  obtain ⟨length', each'⟩ := two
  refine String.toList_inj.1 (List.ext_getElem (length.trans length'.symm) fun i small small' => ?_)
  exact Char.toNat_inj.1 ((each i _ (List.getElem?_eq_getElem small)).symm.trans
    (each' i _ (List.getElem?_eq_getElem small')))

theorem holds_unique {file : File} {start stop : Nat} {value : Value} (one : Holds file start stop value) :
    ∀ {stop' value'}, Holds file start stop' value' → stop = stop' ∧ value = value' := by
  intro stop' value' two
  refine Holds.rec (file := file)
    (motive_1 := fun start stop value _ =>
      ∀ {stop' value'}, Holds file start stop' value' → stop = stop' ∧ value = value')
    (motive_2 := fun start stop count items _ =>
      ∀ {stop' items'}, HoldsItems file start stop' count items' → stop = stop' ∧ items = items')
    (motive_3 := fun start stop count entries _ =>
      ∀ {stop' entries'}, HoldsEntries file start stop' count entries' →
        stop = stop' ∧ entries = entries')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ one two
  all_goals clear two one
  · intro start stop value head stop' value' two
    cases two with
    | value head' => cases head.symm.trans head'; exact ⟨rfl, rfl⟩
    | text head' => cases head.symm.trans head'
    | array head' => cases head.symm.trans head'
    | map head' => cases head.symm.trans head'
  · intro start next count text head own stop' value' two
    cases two with
    | text head' own' =>
      cases head.symm.trans head'
      exact ⟨rfl, congrArg _ (text_unique own own')⟩
    | value head' => cases head.symm.trans head'
    | array head' => cases head.symm.trans head'
    | map head' => cases head.symm.trans head'
  · intro start next stop count items head _ same stop' value' two
    cases two with
    | array head' own' =>
      cases head.symm.trans head'
      obtain ⟨rfl, rfl⟩ := same own'
      exact ⟨rfl, rfl⟩
    | value head' => cases head.symm.trans head'
    | text head' => cases head.symm.trans head'
    | map head' => cases head.symm.trans head'
  · intro start next stop count entries head _ same stop' value' two
    cases two with
    | map head' own' =>
      cases head.symm.trans head'
      obtain ⟨rfl, rfl⟩ := same own'
      exact ⟨rfl, rfl⟩
    | value head' => cases head.symm.trans head'
    | text head' => cases head.symm.trans head'
    | array head' => cases head.symm.trans head'
  · intro start stop' items' two
    cases two
    exact ⟨rfl, rfl⟩
  · intro start next stop count first rest _ _ sameFirst sameRest stop' items' two
    cases two with
    | cons own' later' =>
      obtain ⟨rfl, rfl⟩ := sameFirst own'
      obtain ⟨rfl, rfl⟩ := sameRest later'
      exact ⟨rfl, rfl⟩
  · intro start stop' entries' two
    cases two
    exact ⟨rfl, rfl⟩
  · intro start middle next stop count key first rest _ _ _ _ sameKey sameFirst sameRest stop' entries' two
    cases two with
    | cons key' own' later' _ =>
      obtain ⟨rfl, same⟩ := sameKey key'
      cases same
      obtain ⟨rfl, rfl⟩ := sameFirst own'
      obtain ⟨rfl, rfl⟩ := sameRest later'
      exact ⟨rfl, rfl⟩

/-! ### Metadata -/

open Metadata (Distinct has_unique)

theorem number_unique {value : Value} {key : String} {first second : Nat} (distinct : Distinct value)
    (one : Has value key (.int first)) (two : Has value key (.int second)) : first = second := by
  have same := has_unique distinct one two
  simpa using same

theorem text_value_unique {value : Value} {key : String} {first second : String}
    (distinct : Distinct value) (one : Has value key (.text first)) (two : Has value key (.text second)) :
    first = second := by
  have same := has_unique distinct one two
  simpa using same

theorem optional_unique {α : Type} {value : Value} {key : String} {form : α → Value}
    (injective : ∀ {a b}, form a = form b → a = b) {first second : Option α} (distinct : Distinct value)
    (one : MayHave value key (first.map form)) (two : MayHave value key (second.map form)) :
    first = second := by
  cases first with
  | none =>
    cases second with
    | none => rfl
    | some => exact absurd two (one _)
  | some =>
    cases second with
    | none => exact absurd one (two _)
    | some => exact congrArg some (injective (has_unique distinct one two))

theorem param_unique {value : Value} {first second : Param} (distinct : Distinct value)
    (one : ParamIs value first) (two : ParamIs value second) : first = second := by
  have texts : ∀ {a b : String}, Value.text a = .text b → a = b := fun same => by simpa using same
  obtain ⟨name, offset, size, kind, space⟩ := first
  obtain ⟨name', offset', size', kind', space'⟩ := second
  obtain rfl : name = name' := optional_unique texts distinct one.name two.name
  obtain rfl : offset = offset' := number_unique distinct one.offset two.offset
  obtain rfl : size = size' := number_unique distinct one.size two.size
  obtain rfl : kind = kind' := text_value_unique distinct one.kind two.kind
  obtain rfl : space = space' := optional_unique texts distinct one.space two.space
  rfl

theorem params_unique {args : List Value} (distinct : ∀ arg ∈ args, Distinct arg) :
    ∀ {first second : List Param}, List.Forall₂ ParamIs args first → List.Forall₂ ParamIs args second →
      first = second := by
  induction args with
  | nil => intro first second one two; cases one; cases two; rfl
  | cons arg rest ih =>
    intro first second one two
    cases one with
    | cons own later =>
      cases two with
      | cons own' later' =>
        rw [param_unique (distinct _ List.mem_cons_self) own own',
          ih (fun arg member => distinct arg (List.mem_cons_of_mem _ member)) later later']

theorem flag_unique {has : Prop} {first second : Bool} (one : if first then has else ¬has)
    (two : if second then has else ¬has) : first = second := by
  cases first <;> cases second <;> simp_all

theorem metadata_unique {file : File} {start stop : Nat} {value : Value} (held : Holds file start stop value)
    {first second : Metadata} (one : MetadataIs value first) (two : MetadataIs value second) :
    first = second := by
  have distinct := holds_distinct held
  have numbers : ∀ {a b : Nat}, Value.int a = .int b → a = b := fun same => by simpa using same
  have params : first.params = second.params := by
    obtain ⟨args, has, own⟩ := one.params
    obtain ⟨args', has', own'⟩ := two.params
    rcases has with has | ⟨missing, rfl⟩
    · rcases has' with has' | ⟨missing, rfl⟩
      · obtain rfl : args = args' := by
          have same := has_unique distinct has has'
          simpa using same
        obtain ⟨_, _, array⟩ := has_holds held has
        refine params_unique (fun arg member => ?_) own own'
        obtain ⟨_, _, item⟩ := array_holds array arg member
        exact holds_distinct item
      · exact absurd has (missing _)
    · rcases has' with has' | ⟨_, rfl⟩
      · exact absurd has' (missing _)
      · exact (List.forall₂_nil_left_iff.1 own).trans (List.forall₂_nil_left_iff.1 own').symm
  have workgroup : first.workgroup = second.workgroup := by
    have a := one.workgroup
    have b := two.workgroup
    have zero : ∀ {x y z : Nat}, Has value ".reqd_workgroup_size" (.array [.int x, .int y, .int z]) ∧
        0 < x * y * z → ¬(MayHave value ".reqd_workgroup_size" none ∨
          Has value ".reqd_workgroup_size" (.array [.int 0, .int 0, .int 0])) := by
      rintro x y z ⟨has, whole⟩ (missing | zeros)
      · exact missing _ has
      · have same := has_unique distinct has zeros
        simp only [Value.array.injEq, List.cons.injEq, Value.int.injEq, and_true] at same
        have : x = 0 := by omega
        simp [this] at whole
    generalize first.workgroup = shape at a ⊢
    generalize second.workgroup = shape' at b ⊢
    rcases shape with _ | ⟨x, y, z⟩ <;> rcases shape' with _ | ⟨x', y', z'⟩
    · rfl
    · exact absurd a (zero b)
    · exact absurd b (zero a)
    · have same := has_unique distinct a.1 b.1
      simp only [Value.array.injEq, List.cons.injEq, Value.int.injEq, and_true] at same
      obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ y = y' ∧ z = z' := by omega
      rfl
  have name := text_value_unique distinct one.name two.name
  have symbol := text_value_unique distinct one.symbol two.symbol
  have kernargBytes := number_unique distinct one.kernargBytes two.kernargBytes
  have kernargAlign := number_unique distinct one.kernargAlign two.kernargAlign
  have groupBytes := number_unique distinct one.groupBytes two.groupBytes
  have privateBytes := number_unique distinct one.privateBytes two.privateBytes
  have waveSize := number_unique distinct one.waveSize two.waveSize
  have sgprs := number_unique distinct one.sgprs two.sgprs
  have vgprs := number_unique distinct one.vgprs two.vgprs
  have agprs := optional_unique numbers distinct one.agprs two.agprs
  have maxWorkgroup := number_unique distinct one.maxWorkgroup two.maxWorkgroup
  have dynamicStack := flag_unique one.dynamicStack two.dynamicStack
  have uniform := flag_unique one.uniform two.uniform
  clear one two distinct numbers
  cases first
  cases second
  dsimp only at params workgroup name symbol kernargBytes kernargAlign groupBytes privateBytes waveSize
  dsimp only at sgprs vgprs agprs maxWorkgroup dynamicStack uniform
  rw [params, workgroup, name, symbol, kernargBytes, kernargAlign, groupBytes, privateBytes, waveSize,
    sgprs, vgprs, agprs, maxWorkgroup, dynamicStack, uniform]

theorem described_unique {file : File} {start stop : Nat} {top : Value} (held : Holds file start stop top)
    {symbol : String} {first second : Metadata} (one : DescribedBy top symbol first)
    (two : DescribedBy top symbol second) : first = second := by
  obtain ⟨kernels, i, own, has, here, is_, named, _⟩ := one
  obtain ⟨kernels', j, own', has', here', is', _, only⟩ := two
  obtain rfl : kernels = kernels' := by
    have same := has_unique (holds_distinct held) has has'
    simpa using same
  have same := only i own here (by rw [← named]; exact is_.symbol)
  subst same
  cases here.symm.trans here'
  obtain ⟨_, _, array⟩ := has_holds held has
  obtain ⟨_, _, item⟩ := array_holds array own (List.mem_of_getElem? here)
  exact metadata_unique item is_ is'

theorem kernel_unique_expected : KernelUniqueExpected := by
  intro file name k other one two
  obtain ⟨text, rodata, table, names, note, _, d, start, top, textIs, rodataIs, tableIs, namesIs, noteIs,
    named, target, defined, _, ends, offset, _, _, words, descriptorAt, _, startAt, _, _, descriptor,
    descriptorWords, _, noted, _, described, _⟩ := one
  obtain ⟨text', rodata', table', names', note', _, d', start', top', textIs', rodataIs', tableIs',
    namesIs', noteIs', named', target', defined', _, ends', offset', _, _, words', descriptorAt', _,
    startAt', _, _, descriptor', descriptorWords', _, noted', _, described', _⟩ := two
  obtain rfl := section_unique textIs textIs'
  obtain rfl := section_unique rodataIs rodataIs'
  obtain rfl := section_unique tableIs tableIs'
  obtain rfl := section_unique namesIs namesIs'
  obtain rfl := section_unique noteIs noteIs'
  obtain rfl := defined_unique descriptorAt descriptorAt'
  obtain rfl : start = start' := startAt.trans startAt'.symm
  have held := noted.2.2.2.2
  obtain ⟨_, rfl⟩ := holds_unique held noted'.2.2.2.2
  have address := defined_unique defined defined'
  rw [← address] at ends' offset'
  have length : k.words.length = other.words.length := by
    have := end_unique ends ends'
    omega
  have offset : k.offset = other.offset := offset.trans offset'.symm
  have code : k.words = other.words := by
    refine List.ext_getElem? fun i => ?_
    by_cases small : i < k.words.length
    · rw [words i small, words' i (by omega), offset]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have id := target_unique target target'
  have descriptor := descriptor.trans descriptor'.symm
  have descriptorWords := descriptorWords.trans descriptorWords'.symm
  have metadata := described_unique held described described'
  have name := named.trans named'.symm
  clear ends ends' defined defined' target target' words words' described described'
  cases k
  cases other
  dsimp only at name id descriptor descriptorWords metadata address offset code
  rw [name, id, descriptor, descriptorWords, metadata, address, offset, code]

theorem readers_agree_expected : ReadersAgreeExpected :=
  fun _ meets _ _ _ _ own other =>
    kernel_unique_expected _ _ _ _ (kernel_expected _ _ _ own) (meets _ _ _ other)

theorem wrong_readers_expected : WrongReadersExpected := by
  have changed : ((Captures.bwdPreprocess950.kernel "_bwd_preprocess").map fun k =>
      wrongKernels.all fun change => decide (change k ≠ k)) = .ok true := by decide +kernel
  intro change member meets
  cases read : Captures.bwdPreprocess950.kernel "_bwd_preprocess" with
  | error => rw [read] at changed; cases changed
  | ok k =>
    rw [read] at changed
    have differs := List.all_eq_true.1 (Except.ok.inj changed) change member
    exact of_decide_eq_true differs (readers_agree_expected _ meets _ _ _ _ read (by rw [read]; rfl))

end AMDGPU.Frontend
