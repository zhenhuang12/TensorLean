import AMDGPU.Lowering.Contract.Binding
import AMDGPU.Lowering.Contract.PtxBindingSpec

namespace AMDGPU.Lowering.Contract

open Lean (Json)
open Spec Spec.Numerics

/-! ### Values -/

theorem ptx_values_expected : PtxValuesExpected := by
  intro 𝕜 _ binding placement launch L passes name
  cases bound : binding name with
  | none => simp [srcVar, Binding.ofPtx, bound]
  | some var =>
    have passed := passes name var bound
    simp only [Binding.ofPtx, srcVar, bound, Option.bind_some]
    cases var with
    | param param offset type =>
      simp only [PassesVar] at passed
      simp only [Ptx.Launch.value, Ptx.Var.place, passed]
      cases placement.param param offset <;> rfl
    | descriptor param offset field type =>
      cases field with
      | base =>
        cases type with
        | pointer target =>
          simp only [PassesVar] at passed
          simp only [Ptx.Launch.value, Ptx.Var.place, passed]
          cases placement.base param offset <;> rfl
        | _ => rfl
      | stride k elementBytes =>
        cases elementBytes with
        | zero =>
          simp only [Ptx.Launch.value, Ptx.Var.place, Ptx.Launch.count]
          cases launch.descriptor param offset with
          | none => rfl
          | some map => cases found : map.strides[k]? <;> simp
        | succ bytes =>
          simp only [PassesVar] at passed
          simp only [Ptx.Launch.value, Ptx.Var.place, passed]
          cases placement.count param offset (.stride k (bytes + 1)) type <;> rfl
      | dim k =>
        simp only [PassesVar] at passed
        simp only [Ptx.Launch.value, Ptx.Var.place, passed]
        cases placement.count param offset (.dim k) type <;> rfl
    | launch var =>
      cases var <;> simp only [PassesVar] at passed <;>
        simp [Ptx.Launch.value, Ptx.Var.place, Dispatch.value, passed]
    | _ => rfl

/-! ### A dispatch for every launch -/

theorem loadNat_congr {memory other : Memory} {address place count : ℕ}
    (same : ∀ k < count, memory (address + k) = other (place + k)) :
    loadNat memory address count = loadNat other place count := by
  unfold loadNat
  have step (list : List ℕ) (inside : ∀ k ∈ list, k < count) :
      list.foldr (fun k value => (memory (address + k)).toNat + 256 * value) 0 =
        list.foldr (fun k value => (other (place + k)).toNat + 256 * value) 0 := by
    induction list with
    | nil => rfl
    | cons k rest known =>
      simp only [List.foldr_cons]
      rw [known fun other member => inside other (List.mem_cons_of_mem _ member), same k (inside k List.mem_cons_self)]
  exact step _ fun k member => List.mem_range.mp member

/-- Eight bytes of a number with 64 bits. -/
theorem loadNat_number {memory : Memory} {address number : ℕ} (small : number < 2 ^ 64)
    (bytes : ∀ k < 8, memory (address + k) = BitVec.ofNat 8 (number / 256 ^ k)) : loadNat memory address 8 = number := by
  simp only [loadNat, List.range, List.range.loop, List.foldr, bytes 0 (by omega), bytes 1 (by omega), bytes 2 (by omega),
    bytes 3 (by omega), bytes 4 (by omega), bytes 5 (by omega), bytes 6 (by omega), bytes 7 (by omega), BitVec.toNat_ofNat]
  norm_num at small ⊢
  omega

/-- What the host puts in the argument for a field of a descriptor. -/
def fieldNumber {𝕜 : Type} (launch : Ptx.Launch 𝕜) (key : String × ℕ × Ptx.Field) : Option ℕ :=
  match key.2.2 with
  | .base => (launch.descriptor key.1 key.2.1).map Descriptor.base
  | field => launch.count key.1 key.2.1 field

def fieldKey : String × Ptx.Var → Option (String × ℕ × Ptx.Field)
  | (_, .descriptor name offset field _) => some (name, offset, field)
  | _ => none

/-- The block, and behind it eight bytes for each field in `keys`. -/
def passedBytes {𝕜 : Type} (launch : Ptx.Launch 𝕜) (keys : List (String × ℕ × Ptx.Field)) (block : Memory) (size : ℕ) : Memory :=
  fun address =>
    if address < size then block address
    else BitVec.ofNat 8 (((keys[(address - size) / 8]?).bind (fieldNumber launch)).getD 0 / 256 ^ ((address - size) % 8))

theorem load_field {𝕜 : Type} {launch : Ptx.Launch 𝕜} {keys : List (String × ℕ × Ptx.Field)} {block : Memory} {size : ℕ}
    {key : String × ℕ × Ptx.Field} {number : ℕ} (member : key ∈ keys) (is : fieldNumber launch key = some number)
    (small : number < 2 ^ 64) : loadNat (passedBytes launch keys block size) (size + 8 * keys.idxOf key) 8 = number := by
  refine loadNat_number small fun k inside => ?_
  have place : (size + 8 * keys.idxOf key + k - size) / 8 = keys.idxOf key := by omega
  have rest : (size + 8 * keys.idxOf key + k - size) % 8 = k := by omega
  have found : keys[keys.idxOf key]? = some key := by
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem member), List.getElem_idxOf]
  simp only [passedBytes, place, rest, found, Option.bind_some, is, Option.getD_some]
  rw [ite_eq_right (by omega)]

theorem load_block {𝕜 : Type} {launch : Ptx.Launch 𝕜} {keys : List (String × ℕ × Ptx.Field)} {block : Memory} {size address count : ℕ}
    (inside : address + count ≤ size) :
    loadNat (passedBytes launch keys block size) address count = loadNat block address count :=
  loadNat_congr fun k small => ite_eq_left (by omega)

/-- What a pointer or the launch adds has no type. -/
theorem added_untyped {vars : List (String × Ptx.Var)} {name : String} {var : Ptx.Var}
    (member : (name, var) ∈ vars.flatMap ptxElementNames ++ ptxLaunchNames) (typed : var.type? ≠ none) : False := by
  simp only [List.mem_append, List.mem_flatMap] at member
  rcases member with ⟨⟨_, source⟩, _, named⟩ | named
  · unfold ptxElementNames at named
    split at named
    · rename_i target _
      cases target <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, Option.mem_toList,
        Option.map_eq_some_iff, Prod.mk.injEq] at named
      · rcases named with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact typed rfl
      all_goals obtain ⟨_, _, _, rfl⟩ := named; exact typed rfl
    · rename_i target _
      cases target <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or, Option.mem_toList,
        Option.map_eq_some_iff, Prod.mk.injEq] at named
      · rcases named with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;> exact typed rfl
      all_goals obtain ⟨_, _, _, rfl⟩ := named; exact typed rfl
    · cases named
  · simp only [ptxLaunchNames, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at named
    rcases named with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact typed rfl

/-- A variable with a type is one of the file. -/
theorem bound_in_file {vars : List (String × Ptx.Var)} {name : String} {var : Ptx.Var}
    (bound : ptxBinding vars name = some var) (typed : var.type? ≠ none) : (name, var) ∈ vars := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp bound
  have member : (name, var) ∈ vars ++ (vars.flatMap ptxElementNames ++ ptxLaunchNames) := by
    rw [← List.append_assoc, same]; simp
  exact (List.mem_append.mp member).elim id fun added => (added_untyped added typed).elim

/-- The names that a pointer adds are constants. -/
theorem element_not_launch {vars : List (String × Ptx.Var)} {name : String} {launch : Ptx.LaunchVar}
    (member : (name, Ptx.Var.launch launch) ∈ vars.flatMap ptxElementNames) : False := by
  obtain ⟨⟨_, source⟩, _, named⟩ := List.mem_flatMap.mp member
  unfold ptxElementNames at named
  split at named
  · rename_i target _
    cases target <;> simp at named
  · rename_i target _
    cases target <;> simp at named
  · cases named

theorem ptx_passed_expected : PtxPassedExpected := by
  intro 𝕜 _ vars launch block start args size extent passed blocks small grid
  let keys := vars.filterMap fieldKey
  let argument (key : String × ℕ × Ptx.Field) : ℕ := size + 8 * keys.idxOf key
  let placement : Placement :=
    { param := fun name offset => (start name).map (· + offset)
      base := fun name offset => (fieldNumber launch (name, offset, .base)).map fun _ => argument (name, offset, .base)
      count := fun name offset field _ =>
        (launch.count name offset field).map fun _ => ⟨argument (name, offset, field), .w64, false⟩
      cluster := launch.cluster }
  let L : Dispatch :=
    { groups := launch.grid, groupSize := extent, kernargBase := 0, kernarg := passedBytes launch keys block size
      dispatchId := BitVec.ofNat 64 launch.gridId }
  have count (name : String) (offset : ℕ) (field : Ptx.Field) (type : SrcType) (name' : String)
      (member : (name', Ptx.Var.descriptor name offset field type) ∈ vars) (other : field ≠ .base) :
      (launch.count name offset field).map (fun count => SrcValue.int (𝕜 := 𝕜) count) =
        (placement.count name offset field type).bind fun argument =>
          argumentValue (𝕜 := 𝕜) L argument.offset (.int argument.width argument.signed) := by
    cases is : launch.count name offset field with
    | none => simp [placement, is]
    | some number =>
      have bound : number < 2 ^ 64 := by
        cases field with
        | base => exact absurd rfl other
        | stride k elementBytes =>
          simp only [Ptx.Launch.count, Option.bind_eq_bind, Option.bind_eq_some_iff] at is
          obtain ⟨map, found, bytes, listed, is⟩ := is
          split at is
          · cases is
          · cases is
            exact lt_of_le_of_lt (Nat.div_le_self _ _) ((small _ _ _ found).2.1 _ (List.mem_of_getElem? listed))
        | dim k =>
          simp only [Ptx.Launch.count, Option.bind_eq_bind, Option.bind_eq_some_iff] at is
          obtain ⟨map, found, listed⟩ := is
          exact (small _ _ _ found).2.2 _ (List.mem_of_getElem? listed)
      have key : (name, offset, field) ∈ keys := List.mem_filterMap.mpr ⟨_, member, rfl⟩
      have number_ : fieldNumber launch (name, offset, field) = some number := by
        cases field with
        | base => exact absurd rfl other
        | _ => exact is
      have load := load_field (block := block) (size := size) key number_ bound
      simp only [placement, is, Option.map_some, Option.bind_some, argumentValue, L, MemRead.load, SrcType.width?, Width.bytes,
        argument, load, SrcType.decode]
      rfl
  have field_fits (key : String × ℕ × Ptx.Field) (member : key ∈ keys) (type : SrcType) (wide : type.width? = some .w64) :
      (SrcVar.kernarg (argument key) type).fits (args ++ (List.range keys.length).map fun k => ⟨size + 8 * k, 8⟩) = true := by
    rw [fits_expected.1]
    exact ⟨.w64, wide, _, List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.mpr (List.idxOf_lt_length_of_mem member))),
      le_rfl, le_rfl⟩
  refine ⟨placement, L, keys.length, fun name var bound => ?_, ?_⟩
  rotate_left
  · rintro ⟨name, var⟩ member written placed is
    cases var with
    | param param offset type =>
      simp only [Ptx.Var.place, placement, Option.map_eq_some_iff] at is
      obtain ⟨_, ⟨first, starts, rfl⟩, rfl⟩ := is
      obtain ⟨width, wide⟩ := written_width (written type rfl)
      obtain ⟨arg, listed, place⟩ := passed.inside _ _ _ (List.mem_map_of_mem (f := Prod.snd) member) _ starts _ wide
      exact (fits_expected.1 _ _ _).mpr ⟨width, wide, arg, List.mem_append_left _ listed, place⟩
    | descriptor param offset field type =>
      have key : (param, offset, field) ∈ keys := List.mem_filterMap.mpr ⟨_, member, rfl⟩
      cases field with
      | base =>
        cases type with
        | pointer target =>
          simp only [Ptx.Var.place, placement, Option.map_eq_some_iff] at is
          obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := is
          exact field_fits _ key _ rfl
        | _ => cases is
      | stride k elementBytes =>
        cases elementBytes with
        | zero => cases is
        | succ =>
          simp only [Ptx.Var.place, placement, Option.map_eq_some_iff] at is
          obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := is
          exact field_fits _ key _ rfl
      | dim k =>
        simp only [Ptx.Var.place, placement, Option.map_eq_some_iff] at is
        obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := is
        exact field_fits _ key _ rfl
    | launch var => cases var <;> cases is <;> rfl
    | _ => cases is; rfl
  cases var with
  | param param offset type =>
    have member := List.mem_map_of_mem (f := Prod.snd) (bound_in_file bound (by simp [Ptx.Var.type?]))
    simp only [PassesVar, passed.value _ _ _ member, placement]
    cases first : start param with
    | none => rfl
    | some first =>
      simp only [Option.bind_some, Option.map_some, argumentValue, L, MemRead.load]
      cases width : type.width? with
      | none => rfl
      | some width =>
        simp only [Option.bind_some]
        obtain ⟨arg, listed, _, ends⟩ := passed.inside _ _ _ member _ ‹_› _ width
        rw [load_block (ends.trans (passed.within arg listed))]
  | descriptor param offset field type =>
    have member := bound_in_file bound (by simp [Ptx.Var.type?])
    cases field with
    | base =>
      cases type with
      | pointer target =>
        simp only [PassesVar, placement, fieldNumber]
        cases found : launch.descriptor param offset with
        | none => rfl
        | some map =>
          have key : (param, offset, Ptx.Field.base) ∈ keys := List.mem_filterMap.mpr ⟨_, member, rfl⟩
          have load := load_field (launch := launch) (block := block) (size := size) (number := map.base) key
            (by simp [fieldNumber, found]) (small _ _ _ found).1
          simp only [Option.map_some, Option.bind_some, argumentValue, L, MemRead.load, SrcType.width?, Width.bytes, argument, load,
            SrcType.decode]
      | _ => trivial
    | stride k elementBytes => exact count _ _ _ _ _ member (by simp)
    | dim k => exact count _ _ _ _ _ member (by simp)
  | launch var =>
    cases var with
    | grid => rfl
    | block => exact blocks
    | cluster => rfl
    | gridId =>
      simp only [PassesVar, L, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt grid).symm
  | _ => trivial

/-! ### Binding files -/

theorem formatName_ptx {format : FloatFormat} (known : format ∈ ptxFormats) :
    formatName format = format.name ∧ (floatWidth? format).map Width.bytes = wholeBytes (.float format) := by
  simp only [ptxFormats, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- `placed` has the names of `vars` in their order, each with its AMDGPU variable. -/
def PlacedAs (placement : Placement) (vars : List (String × Ptx.Var)) (placed : List (String × SrcVar)) : Prop :=
  List.Forall₂ (fun var bound => bound.1 = var.1 ∧ var.2.place placement = some bound.2) vars placed

theorem PlacedAs.lookup {placement : Placement} {vars : List (String × Ptx.Var)} {placed : List (String × SrcVar)}
    (placedAs : PlacedAs placement vars placed) (name : String) :
    placed.lookup name = (vars.lookup name).bind (Ptx.Var.place placement) ∧ ((vars.lookup name).isSome = (placed.lookup name).isSome) := by
  induction placedAs with
  | nil => exact ⟨rfl, rfl⟩
  | @cons var bound _ _ same _ known =>
    obtain ⟨varName, var⟩ := var
    obtain ⟨boundName, bound⟩ := bound
    obtain ⟨rfl, same⟩ := same
    simp only [List.lookup_cons]
    cases name == boundName with
    | true => exact ⟨same.symm, rfl⟩
    | false => exact known

theorem placed_of_mapM {placement : Placement} : ∀ {vars : List (String × Ptx.Var)} {placed : List (String × SrcVar)},
    vars.mapM (fun var => (var.2.place placement).map (var.1, ·)) = some placed → PlacedAs placement vars placed
  | [], placed, same => by cases same; exact .nil
  | var :: rest, placed, same => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at same
    obtain ⟨_, ⟨bound, is, rfl⟩, others, known, same⟩ := same
    cases same
    exact .cons ⟨rfl, is⟩ (placed_of_mapM known)

theorem PlacedAs.append {placement : Placement} {vars others : List (String × Ptx.Var)} {placed more : List (String × SrcVar)}
    (first : PlacedAs placement vars placed) (second : PlacedAs placement others more) :
    PlacedAs placement (vars ++ others) (placed ++ more) := by
  induction first with
  | nil => exact second
  | cons same _ known => exact .cons same known

/-- The names that the pointers among the variables add. -/
theorem PlacedAs.elements {placement : Placement} {vars : List (String × Ptx.Var)} {placed : List (String × SrcVar)}
    (placedAs : PlacedAs placement vars placed) (written : ∀ var ∈ vars, ∀ type, var.2.type? = some type → PtxWritten type) :
    PlacedAs placement (vars.flatMap ptxElementNames) (placed.flatMap elementVars) := by
  induction placedAs with
  | nil => exact .nil
  | @cons var bound _ _ same _ known =>
    refine PlacedAs.append ?_ (known fun var member => written var (List.mem_cons_of_mem _ member))
    have typed := written var List.mem_cons_self
    obtain ⟨_, var⟩ := var
    obtain ⟨name, bound⟩ := bound
    obtain ⟨rfl, same⟩ := same
    have pointer (offset : ℕ) (target : SrcType) (known : PtxWritten (.pointer target)) :
        PlacedAs placement (ptxElementNames (name, .param "" 0 (.pointer target)))
          (elementVars (name, .kernarg offset (.pointer target))) := by
      cases target with
      | float format =>
        cases known with
        | pointer known =>
          cases known with
          | float known =>
            obtain ⟨named, bytes⟩ := formatName_ptx known
            simp only [ptxElementNames, elementVars, named, ← bytes, List.cons_append, List.nil_append]
            refine .cons ⟨rfl, rfl⟩ ?_
            cases floatWidth? format with
            | none => exact .nil
            | some width => exact .cons ⟨rfl, rfl⟩ .nil
      | int width signed => exact .cons ⟨rfl, rfl⟩ .nil
      | bool => exact .nil
      | pointer target => exact .nil
    have none_ (offset : ℕ) (type : SrcType) (other : ∀ target, type ≠ .pointer target) :
        elementVars (name, .kernarg offset type) = [] := by
      cases type with
      | pointer target => exact absurd rfl (other target)
      | _ => rfl
    cases var with
    | param param offset type =>
      simp only [Ptx.Var.place, Option.map_eq_some_iff] at same
      obtain ⟨place, _, rfl⟩ := same
      cases type with
      | pointer target => exact pointer place target (typed _ rfl)
      | _ => exact .nil
    | descriptor param offset field type =>
      cases field with
      | base =>
        cases type with
        | pointer target =>
          simp only [Ptx.Var.place, Option.map_eq_some_iff] at same
          obtain ⟨place, _, rfl⟩ := same
          exact pointer place target (typed _ rfl)
        | _ => cases same
      | stride k elementBytes =>
        cases elementBytes with
        | zero => cases same
        | succ =>
          simp only [Ptx.Var.place, Option.map_eq_some_iff] at same
          obtain ⟨place, _, rfl⟩ := same
          exact .nil
      | dim k =>
        simp only [Ptx.Var.place, Option.map_eq_some_iff] at same
        obtain ⟨place, _, rfl⟩ := same
        exact .nil
    | launch var => cases var <;> cases same <;> exact .nil
    | _ => cases same; exact .nil

/-- The extents of a cluster, which the placed file has before the names that pointers add. -/
def clusterVars (placement : Placement) : List (String × SrcVar) :=
  [("clusterDim.x", .compileTime placement.cluster.x), ("clusterDim.y", .compileTime placement.cluster.y),
    ("clusterDim.z", .compileTime placement.cluster.z)]

/-- No added name is that of a cluster's extent, whose last letter is an axis. -/
theorem element_not_cluster {vars : List (String × SrcVar)} {name : String}
    (cluster : name ∈ ["clusterDim.x", "clusterDim.y", "clusterDim.z"]) : (vars.flatMap elementVars).lookup name = none := by
  have last : name.toList.getLast? = some 'x' ∨ name.toList.getLast? = some 'y' ∨ name.toList.getLast? = some 'z' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at cluster
    rcases cluster with rfl | rfl | rfl <;> decide
  rw [List.lookup_eq_none_iff]
  rintro ⟨other, var⟩ member
  obtain ⟨⟨source, kind⟩, _, named⟩ := List.mem_flatMap.mp member
  have ends : other.toList.getLast? = some 'e' ∨ other.toList.getLast? = some 's' := by
    have dtype (source : String) : (source ++ ".dtype").toList.getLast? = some 'e' := by
      rw [String.toList_append, List.getLast?_append]; rfl
    have bytes (source : String) : (source ++ ".elementBytes").toList.getLast? = some 's' := by
      rw [String.toList_append, List.getLast?_append]; rfl
    unfold elementVars at named
    split at named
    · rcases List.mem_cons.mp named with same | named
      · cases same; exact .inl (dtype _)
      · obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp named)
        cases same; exact .inr (bytes _)
    · cases List.mem_singleton.mp named; exact .inr (bytes _)
    · cases named
  simp only [bne_iff_ne, ne_eq]
  rintro rfl
  rcases last with last | last | last <;> rw [last] at ends <;> revert ends <;> decide

theorem ptx_file_expected : PtxFileExpected := by
  intro placement vars placed written same
  obtain ⟨own, listed, rfl⟩ := Option.map_eq_some_iff.mp same
  have placedAs := placed_of_mapM listed
  funext name
  have first := placedAs.lookup name
  have second := (placedAs.elements written).lookup name
  have none_ : (clusterVars placement).flatMap elementVars = [] := rfl
  change ((own ++ clusterVars placement) ++ (own ++ clusterVars placement).flatMap elementVars ++ dispatchVars).lookup name =
    ((vars ++ vars.flatMap ptxElementNames ++ ptxLaunchNames).lookup name).bind _
  rw [List.flatMap_append, none_, List.append_nil]
  simp only [List.lookup_append]
  have joined {α β : Type} (a b : Option α) (f : α → Option β) (c : Option β) (is : c = a.bind f) (kept : a.isSome = c.isSome) :
      (a.or b).bind f = c.or (b.bind f) := by
    subst is
    cases a with
    | none => rfl
    | some value => cases found : f value <;> simp_all
  rw [Option.or_assoc (o₁ := vars.lookup name), joined _ _ _ _ first.1 first.2, joined _ _ _ _ second.1 second.2]
  rw [Option.or_assoc, Option.or_assoc]
  congr 1
  have launch : (clusterVars placement).lookup name = none ∨ (own.flatMap elementVars).lookup name = none := by
    by_cases is : name ∈ ["clusterDim.x", "clusterDim.y", "clusterDim.z"]
    · exact .inr (element_not_cluster is)
    · refine .inl ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at is
      simp [clusterVars, List.lookup_cons, beq_eq_false_iff_ne.mpr, is]
  have names : ((clusterVars placement).lookup name).or (dispatchVars.lookup name) =
      (ptxLaunchNames.lookup name).bind (Ptx.Var.place placement) := by
    by_cases known : name ∈ ptxLaunchNames.map Prod.fst
    · simp only [ptxLaunchNames, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · have absent : ptxLaunchNames.lookup name = none := List.lookup_eq_none_iff.mpr fun entry member =>
        bne_iff_ne.mpr fun same => known (List.mem_map.mpr ⟨entry, member, same.symm⟩)
      simp only [ptxLaunchNames, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or] at known
      rw [absent]
      simp [clusterVars, dispatchVars, List.lookup_cons, beq_eq_false_iff_ne.mpr, known]
  rw [← names]
  rcases launch with none_ | none_ <;> simp only [none_, Option.none_or]

/-! ### Files that are read -/

theorem reads_unique {target : Target} {json : Json} {first second : SrcVar} (one : ReadsVar target json first)
    (other : ReadsVar target json second) : first = second := by
  have same := (read_var_exact ..).mpr one
  rw [(read_var_exact ..).mpr other] at same
  cases same; rfl

/-- The PTX variable that an entry stands for. -/
def standsFor (target : Target) (json : Json) : Ptx.Var :=
  match descriptorOf target json, readVar target json with
  | some descriptor, _ => .descriptor descriptor.name descriptor.byteOffset descriptor.field descriptor.type
  | none, .ok (.kernarg offset type) => .param "" offset type
  | none, .ok (.compileTime value) => .compileTime value
  | none, .ok (.compileTimeReal value) => .compileTimeReal value
  | none, .ok (.compileTimeString name) => .compileTimeString name
  | _, _ => .compileTime 0

/-- Each field of a descriptor at the argument of the first entry that names it, for a stride or an extent with the same type. -/
def placementOf (target : Target) (written : List (String × Json)) (cluster : Extent) : Placement :=
  let argument (name : String) (byteOffset : ℕ) (field : Ptx.Field) (type : Option SrcType) : Option DescriptorField :=
    (written.filterMap fun source => descriptorOf target source.2).find? fun descriptor =>
      decide (descriptor.name = name ∧ descriptor.byteOffset = byteOffset ∧ descriptor.field = field ∧
        ∀ given, type = some given → descriptor.type = given)
  { param := fun _ offset => some offset
    base := fun name byteOffset => (argument name byteOffset .base none).map DescriptorField.offset
    count := fun name byteOffset field type => (argument name byteOffset field (some type)).bind fun descriptor =>
      match descriptor.argument with
      | .int width signed => some ⟨descriptor.offset, width, signed⟩
      | _ => none
    cluster }

theorem count_type {target : Target} {json : Json} {field : Ptx.Field} {type held : SrcType}
    (argument : ArgumentType target json field type held) (other : field ≠ .base) : ∃ width signed, held = .int width signed := by
  cases argument with
  | base => exact absurd rfl other
  | _ => exact ⟨_, _, rfl⟩

theorem descriptor_placed {target : Target} {written : List (String × Json)} (one : OneArgument target written) (cluster : Extent)
    {source : String × Json} (member : source ∈ written) {descriptor : DescriptorField}
    (is : IsDescriptor target source.2 descriptor) :
    (Ptx.Var.descriptor descriptor.name descriptor.byteOffset descriptor.field descriptor.type).place
      (placementOf target written cluster) = some (.kernarg descriptor.offset descriptor.argument) := by
  have found (type : Option SrcType) (own : ∀ given, type = some given → descriptor.type = given) :
      ∃ first, (written.filterMap fun source => descriptorOf target source.2).find? (fun other =>
        decide (other.name = descriptor.name ∧ other.byteOffset = descriptor.byteOffset ∧ other.field = descriptor.field ∧
          ∀ given, type = some given → other.type = given)) = some first ∧ Together first descriptor ∧ first.SameField descriptor ∧
        ∀ given, type = some given → first.type = given := by
    have known : descriptor ∈ written.filterMap fun source => descriptorOf target source.2 :=
      List.mem_filterMap.mpr ⟨source, member, (descriptor_iff ..).mpr is⟩
    have some_ := List.find?_isSome (p := fun other : DescriptorField =>
      decide (other.name = descriptor.name ∧ other.byteOffset = descriptor.byteOffset ∧ other.field = descriptor.field ∧
        ∀ given, type = some given → other.type = given)).mpr
        ⟨descriptor, known, decide_eq_true ⟨rfl, rfl, rfl, own⟩⟩
    obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp some_
    have keyed := List.find?_some found
    simp only [decide_eq_true_eq] at keyed
    obtain ⟨name, place, field, typed⟩ := keyed
    obtain ⟨other, listed, isFirst⟩ := List.mem_filterMap.mp (List.mem_of_find?_eq_some found)
    exact ⟨first, found, (one other listed source member _ ((descriptor_iff ..).mp isFirst)).1 _ is, ⟨name, place, field⟩, typed⟩
  have has := is.1.has
  have argument := is.1.argument
  have count (other : descriptor.field ≠ .base) : (placementOf target written cluster).count descriptor.name descriptor.byteOffset
      descriptor.field descriptor.type = (match descriptor.argument with
        | .int width signed => some ⟨descriptor.offset, width, signed⟩
        | _ => none) := by
    obtain ⟨first, found, together, same, typed⟩ := found (some descriptor.type) (by simp)
    obtain ⟨offset, held⟩ := together.typed same (typed _ rfl)
    simp only [placementOf, found, Option.bind_some, offset, held]
  obtain ⟨name, byteOffset, field, place, type, held⟩ := descriptor
  cases has with
  | @base pointee known =>
    obtain ⟨first, found, together, same, _⟩ := found none (by simp)
    have offset := together.base same same.2.2
    simp only at found offset
    cases argument with
    | base => simp only [Ptx.Var.place, placementOf, found, Option.map_some, offset]
    | given other => exact absurd rfl other
    | other other => exact absurd rfl other
  | @stride k elementBytes some_ _ known =>
    obtain ⟨bytes, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_
    have placed := count (by simp)
    obtain ⟨width, signed, rfl⟩ := count_type argument (by simp)
    simp only at placed
    simp only [Ptx.Var.place, placed, Option.map_some]
  | dim k known =>
    have placed := count (by simp)
    obtain ⟨width, signed, rfl⟩ := count_type argument (by simp)
    simp only at placed
    simp only [Ptx.Var.place, placed, Option.map_some]

theorem entry_placed {target : Target} {written : List (String × Json)} (one : OneArgument target written) (cluster : Extent)
    {source : String × Json} (member : source ∈ written) {read : SrcVar} (reads : ReadsVar target source.2 read) :
    StandsFor target source.2 (standsFor target source.2) ∧
      (standsFor target source.2).place (placementOf target written cluster) = some read := by
  have isRead := (read_var_exact ..).mpr reads
  unfold standsFor
  cases descriptor : descriptorOf target source.2 with
  | some found =>
    have is := (descriptor_iff ..).mp descriptor
    exact ⟨.descriptor is, by rw [reads_unique reads is.2]; exact descriptor_placed one cluster member is⟩
  | none =>
    simp only [isRead]
    cases reads with
    | compileTime value first => exact ⟨.compileTime (.compileTime value first), rfl⟩
    | compileTimeReal mantissa exponent first second =>
      exact ⟨.compileTimeReal (.compileTimeReal mantissa exponent first second), rfl⟩
    | compileTimeString name first second third => exact ⟨.compileTimeString (.compileTimeString name first second third), rfl⟩
    | tensorMap first second third is =>
      have other := (descriptor_iff ..).mpr ⟨is, .tensorMap first second third is⟩
      rw [descriptor] at other
      cases other
    | kernarg offset first second third plain place typed type =>
      exact ⟨.argument plain (.kernarg offset first second third plain place typed type), rfl⟩

theorem placed_map {target : Target} {placement : Placement} {written : List (String × Json)} {bound : List (String × SrcVar)}
    (read : List.Forall₂ (fun source var => var.1 = source.1 ∧ ReadsVar target source.2 var.2) written bound)
    (each : ∀ source ∈ written, ∀ read, ReadsVar target source.2 read → (standsFor target source.2).place placement = some read) :
    PlacedAs placement (written.map fun source => (source.1, standsFor target source.2)) bound := by
  induction read with
  | nil => exact .nil
  | cons same _ known =>
    exact .cons ⟨same.1, each _ List.mem_cons_self _ same.2⟩ (known fun source member => each source (List.mem_cons_of_mem _ member))

theorem entries_read {target : Target} {written : List (String × Json)} {bound : List (String × SrcVar)}
    (read : List.Forall₂ (fun source var => ReadsVar target source.2 var.2) written bound) :
    ∀ source ∈ written, ∃ read, ReadsVar target source.2 read := by
  induction read with
  | nil => simp
  | cons first _ known =>
    intro source member
    rcases List.mem_cons.mp member with rfl | member
    · exact ⟨_, first⟩
    · exact known source member

theorem PlacedAs.mapM {placement : Placement} {vars : List (String × Ptx.Var)} {placed : List (String × SrcVar)}
    (placedAs : PlacedAs placement vars placed) :
    vars.mapM (fun var => (var.2.place placement).map (var.1, ·)) = some placed := by
  induction placedAs with
  | nil => rfl
  | cons same _ known =>
    rw [List.mapM_cons, same.2, known, ← same.1]
    rfl

theorem standsFor_type {target : Target} {json : Json} {var : Ptx.Var} (stands : StandsFor target json var)
    (plain : Lacks json "tensorMap" → ∀ offset type, ReadsVar target json (.kernarg offset type) → PtxWritten type) :
    ∀ type, var.type? = some type → PtxWritten type := by
  intro type typed
  cases stands with
  | @descriptor descriptor is =>
    cases typed
    have has := is.1.has
    obtain ⟨_, _, field, _, type, _⟩ := descriptor
    simp only at has ⊢
    cases has with
    | base known => exact .pointer known
    | stride _ _ known => exact known
    | dim _ known => exact known
  | argument lacks reads => cases typed; exact plain lacks _ _ reads
  | _ => cases typed

theorem ptx_read_expected : PtxReadExpected := by
  intro target args json kernel entry written binding given object read plain
  obtain ⟨entry', written', bound, given', object', reads, one, cluster, extents, rfl⟩ :=
    ((binding_file_exact target args json kernel).1 binding).mp read
  have sameEntry := (kernel_entry_iff ..).mpr given
  rw [(kernel_entry_iff ..).mpr given'] at sameEntry
  cases sameEntry
  rw [object] at object'
  cases object'
  rw [show boundName (bound ++ cluster) = Binding.ofVars (bound ++ cluster) from (funext (bound_names_expected _)).symm]
  let vars := written.toList.map fun source => (source.1, standsFor target source.2)
  have read_ := entries_read (reads.imp fun _ _ held => held.2.1)
  have filed (extent : Extent) : FilePlaced target written.toList (placementOf target written.toList extent) vars := by
    unfold FilePlaced
    rw [List.forall₂_map_right_iff, List.forall₂_same]
    intro source member
    obtain ⟨_, reads⟩ := read_ source member
    exact ⟨rfl, (entry_placed one extent member reads).1, fun read reads => (entry_placed one extent member reads).2⟩
  have placedAs (extent : Extent) : PlacedAs (placementOf target written.toList extent) vars bound :=
    placed_map (reads.imp fun _ _ held => ⟨held.1, held.2.1⟩) fun source member read reads =>
      (entry_placed one extent member reads).2
  have types : ∀ var ∈ vars, ∀ type, var.2.type? = some type → PtxWritten type := by
    intro var member
    obtain ⟨source, listed, rfl⟩ := List.mem_map.mp member
    obtain ⟨_, reads⟩ := read_ source listed
    exact standsFor_type (entry_placed one ⟨1, 1, 1⟩ listed reads).1 (plain source listed)
  have whole (extent : Extent) : Binding.ofVars (bound ++ clusterVars (placementOf target written.toList extent)) =
      Binding.ofPtx (placementOf target written.toList extent) (ptxBinding vars) :=
    ptx_file_expected _ vars _ types (by unfold placeVars; rw [(placedAs extent).mapM]; rfl)
  constructor
  · intro x y z has
    refine ⟨_, vars, filed ⟨x, y, z⟩, rfl, ?_⟩
    rw [← whole]
    have same := (read_cluster_iff ..).mpr extents
    rw [(read_cluster_iff ..).mpr has] at same
    cases same
    rfl
  · intro lacks
    have empty : cluster = [] := by
      have same := (read_cluster_iff ..).mpr extents
      rw [(read_cluster_iff ..).mpr (.none lacks)] at same
      cases same; rfl
    subst empty
    refine ⟨_, vars, filed ⟨1, 1, 1⟩, fun name => ?_⟩
    have own := ((placedAs ⟨1, 1, 1⟩).lookup name).2
    have elements := (((placedAs ⟨1, 1, 1⟩).elements types).lookup name).2
    have notLaunch (axis : Axis) : vars.lookup name ≠ some (.launch (.cluster axis)) := by
      intro is
      obtain ⟨before, after, split_, _⟩ := List.lookup_eq_some_iff.mp is
      have member : (name, Ptx.Var.launch (.cluster axis)) ∈ vars := by rw [split_]; simp
      obtain ⟨source, listed, same⟩ := List.mem_map.mp member
      obtain ⟨_, reads⟩ := read_ source listed
      have stands := (entry_placed one ⟨1, 1, 1⟩ listed reads).1
      rw [(Prod.mk.inj same).2] at stands
      cases stands
    have bindingEq : Binding.ofVars (bound ++ []) name =
        ((bound.lookup name).or ((bound.flatMap elementVars).lookup name)).or (dispatchVars.lookup name) := by
      simp [Binding.ofVars, List.lookup_append, Option.or_assoc]
    have ptxEq : ptxBinding vars name =
        ((vars.lookup name).or ((vars.flatMap ptxElementNames).lookup name)).or (ptxLaunchNames.lookup name) := by
      simp [ptxBinding, List.lookup_append, Option.or_assoc]
    by_cases named : name ∈ ["clusterDim.x", "clusterDim.y", "clusterDim.z"]
    · have noElement := element_not_cluster (vars := bound) named
      rw [noElement] at elements
      have noPtxElement : (vars.flatMap ptxElementNames).lookup name = none := by simpa using elements
      cases found : bound.lookup name with
      | none =>
        rw [found] at own
        have noVar : vars.lookup name = none := by simpa using own
        have unbound : Binding.ofVars (bound ++ []) name = none := by
          rw [bindingEq, found, noElement]
          simp only [List.mem_cons, List.not_mem_nil, or_false] at named
          rcases named with rfl | rfl | rfl <;> rfl
        refine ⟨fun _ => unbound, fun other => ?_⟩
        exfalso
        rw [ptxEq, noVar, noPtxElement] at other
        simp only [List.mem_cons, List.not_mem_nil, or_false] at named
        rcases named with rfl | rfl | rfl
        · exact other .x rfl
        · exact other .y rfl
        · exact other .z rfl
      | some value =>
        rw [found] at own
        obtain ⟨var, isVar⟩ := Option.isSome_iff_exists.mp own
        refine ⟨fun ⟨axis, is⟩ => ?_, fun _ => ?_⟩
        · rw [ptxEq, isVar] at is
          exact absurd (isVar.trans is) (notLaunch axis)
        · rw [← whole, bindingEq, found]
          simp [Binding.ofVars, List.lookup_append, found]
    · have noCluster : (clusterVars (placementOf target written.toList ⟨1, 1, 1⟩)).lookup name = none := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at named
        simp [clusterVars, List.lookup_cons, beq_eq_false_iff_ne.mpr, named]
      refine ⟨fun ⟨axis, is⟩ => ?_, fun _ => ?_⟩
      · exfalso
        obtain ⟨before, after, split_, _⟩ := List.lookup_eq_some_iff.mp is
        have member : (name, Ptx.Var.launch (.cluster axis)) ∈ vars ++ vars.flatMap ptxElementNames ++ ptxLaunchNames := by
          rw [split_]; simp
        cases own_ : vars.lookup name with
        | some var => rw [ptxEq, own_] at is; exact notLaunch axis (own_.trans is)
        | none =>
          cases element : (bound.flatMap elementVars).lookup name with
          | some value =>
            obtain ⟨var, isVar⟩ := Option.isSome_iff_exists.mp (elements.trans (by rw [element]; rfl))
            have placed := (((placedAs ⟨1, 1, 1⟩).elements types).lookup name).1
            rw [ptxEq, own_, isVar] at is
            obtain ⟨before, after, split_, _⟩ := List.lookup_eq_some_iff.mp (isVar.trans is)
            have member : (name, Ptx.Var.launch (.cluster axis)) ∈ vars.flatMap ptxElementNames := by rw [split_]; simp
            exact element_not_launch member
          | none =>
            rw [element] at elements
            have noElement : (vars.flatMap ptxElementNames).lookup name = none := by simpa using elements
            rw [ptxEq, own_, noElement] at is
            obtain ⟨before, after, split_, _⟩ := List.lookup_eq_some_iff.mp is
            have member : (name, Ptx.Var.launch (.cluster axis)) ∈ ptxLaunchNames := by
              rw [split_]; simp
            simp only [ptxLaunchNames, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at member
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at named
            simp_all
      · rw [← whole, bindingEq]
        simp [Binding.ofVars, List.lookup_append, List.flatMap_append, noCluster, show
          (clusterVars (placementOf target written.toList ⟨1, 1, 1⟩)).flatMap elementVars = [] from rfl, Option.or_assoc]

/-! ### A launch with the arguments of a file -/

/-- The bytes of a number that the type holds. -/
theorem loadNat_held {memory : Memory} {address number : ℕ} (width : Width) (small : number < 2 ^ width.bits)
    (bytes : ∀ k < width.bytes, memory (address + k) = BitVec.ofNat 8 (number / 256 ^ k)) :
    loadNat memory address width.bytes = number := by
  cases width with
  | w64 => exact loadNat_number small bytes
  | w8 =>
    simp only [Width.bytes, Width.bits] at small bytes ⊢
    simp only [loadNat, List.range, List.range.loop, List.foldr, bytes 0 (by omega), BitVec.toNat_ofNat]
    norm_num at small ⊢
    omega
  | w16 =>
    simp only [Width.bytes, Width.bits] at small bytes ⊢
    simp only [loadNat, List.range, List.range.loop, List.foldr, bytes 0 (by omega), bytes 1 (by omega), BitVec.toNat_ofNat]
    norm_num at small ⊢
    omega
  | w32 =>
    simp only [Width.bytes, Width.bits] at small bytes ⊢
    simp only [loadNat, List.range, List.range.loop, List.foldr, bytes 0 (by omega), bytes 1 (by omega), bytes 2 (by omega),
      bytes 3 (by omega), BitVec.toNat_ofNat]
    norm_num at small ⊢
    omega

/-- What the source reads from an argument with a field of a descriptor. -/
def fieldValue {𝕜 : Type} (type : SrcType) (number : ℕ) : SrcValue 𝕜 :=
  match type with
  | .pointer target => .pointer number target
  | _ => .int number

theorem load_held {𝕜 : Type} [Field 𝕜] {L : Dispatch} {offset number : ℕ} {type : SrcType} (holds : Holds type number)
    (bytes : ∀ width, type.width? = some width → ∀ k < width.bytes, L.kernarg (offset + k) = BitVec.ofNat 8 (number / 256 ^ k)) :
    argumentValue (𝕜 := 𝕜) L offset type = some (fieldValue type number) := by
  cases type with
  | int width signed =>
    have whole : number < 2 ^ width.bits :=
      lt_of_lt_of_le holds (Nat.pow_le_pow_right (by norm_num) (by split <;> omega))
    have load := loadNat_held width whole (bytes width rfl)
    cases signed with
    | false => simp only [argumentValue, MemRead.load, SrcType.width?, Option.bind_some, load, SrcType.decode, fieldValue]
    | true =>
      have small : number < 2 ^ (width.bits - 1) := holds
      simp only [argumentValue, MemRead.load, SrcType.width?, Option.bind_some, load, SrcType.decode, fieldValue, small, if_true]
  | pointer target =>
    have load := loadNat_held .w64 holds (bytes .w64 rfl)
    simp only [argumentValue, MemRead.load, SrcType.width?, Option.bind_some, load, SrcType.decode, fieldValue]
  | _ => exact holds.elim

theorem loadNat_first (memory : Memory) (address count : ℕ) :
    loadNat memory address (count + 1) = (memory address).toNat + 256 * loadNat memory (address + 1) count := by
  have next : (fun k value : ℕ => (memory (address + k.succ)).toNat + 256 * value) =
      fun k value => (memory (address + 1 + k)).toNat + 256 * value := by
    funext k value
    rw [show address + k.succ = address + 1 + k by omega]
  simp only [loadNat, List.range_succ_eq_map, List.foldr_cons, List.foldr_map, Nat.add_zero]
  rw [next]

theorem loadNat_small (memory : Memory) (address : ℕ) : ∀ count, loadNat memory address count < 256 ^ count
  | 0 => by simp [loadNat]
  | count + 1 => by
    have rest := loadNat_small memory (address + 1) count
    have first := (memory address).isLt
    rw [loadNat_first, Nat.pow_succ]
    omega

/-- Equal numbers have equal bytes. -/
theorem loadNat_bytes {memory other : Memory} : ∀ {address place count : ℕ}, loadNat memory address count = loadNat other place count →
    ∀ k < count, memory (address + k) = other (place + k)
  | address, place, count + 1, same, k, small => by
    rw [loadNat_first, loadNat_first] at same
    have one := (memory address).isLt
    have two := (other place).isLt
    cases k with
    | zero => exact BitVec.eq_of_toNat_eq (by simp only [Nat.add_zero]; omega)
    | succ k =>
      have rest := loadNat_bytes (memory := memory) (other := other) (address := address + 1) (place := place + 1) (count := count) (by omega) k (by omega)
      rwa [show address + 1 + k = address + (k + 1) by omega, show place + 1 + k = place + (k + 1) by omega] at rest

theorem holds_expected : HoldsExpected := by
  intro 𝕜 _ offset number
  let L : Dispatch :=
    { groups := ⟨1, 1, 1⟩, groupSize := ⟨1, 1, 1⟩, kernargBase := 0
      kernarg := fun address => BitVec.ofNat 8 (number / 256 ^ (address - offset)) }
  have bytes (type : SrcType) (width : Width) (_ : type.width? = some width) (k : ℕ) (_ : k < width.bytes) :
      L.kernarg (offset + k) = BitVec.ofNat 8 (number / 256 ^ k) := by simp [L]
  have bound (memory : Memory) (width : Width) : loadNat memory offset width.bytes < 2 ^ width.bits := by
    refine lt_of_lt_of_eq (loadNat_small memory offset width.bytes) ?_
    cases width <;> norm_num [Width.bytes, Width.bits]
  refine ⟨fun width signed => ⟨fun ⟨L, read⟩ => ?_, fun holds => ⟨L, load_held holds (bytes _)⟩⟩,
    fun target => ⟨fun ⟨L, read⟩ => ?_, fun holds => ⟨L, load_held holds (bytes _)⟩⟩⟩
  · have small := bound L.kernarg width
    cases signed with
    | false =>
      simp only [argumentValue, MemRead.load, SrcType.width?, Option.bind_some, SrcType.decode, Option.some.injEq, SrcValue.int.injEq,
        Nat.cast_inj] at read
      rw [← read]; exact small
    | true =>
      simp only [argumentValue, MemRead.load, SrcType.width?, Option.bind_some, SrcType.decode, Option.some.injEq, SrcValue.int.injEq]
        at read
      change number < 2 ^ (width.bits - 1)
      split at read
      · omega
      · have : ((2 ^ width.bits : ℕ) : ℤ) = 2 ^ width.bits := by push_cast; rfl
        omega
  · have small := bound L.kernarg .w64
    simp only [argumentValue, MemRead.load, SrcType.width?, Option.bind_some, SrcType.decode, Option.some.injEq,
      SrcValue.pointer.injEq, and_true, Nat.cast_inj] at read
    rw [← read]; exact small

/-- The bytes of the arguments with the fields of descriptors, and elsewhere those of `memory`. -/
def heldBytes {𝕜 : Type} (launch : Ptx.Launch 𝕜) (fields : List DescriptorField) (memory : Memory) : Memory := fun address =>
  match fields.find? fun field => field.var.overlaps (.kernarg address (.int .w8 false)) with
  | some field =>
    BitVec.ofNat 8 ((launch.number field.name field.byteOffset field.field).getD 0 / 256 ^ (address - field.offset))
  | none => memory address

theorem overlaps_byte (var : SrcVar) (address : ℕ) :
    var.overlaps (.kernarg address (.int .w8 false)) = true ↔ Covers var address := by
  rw [overlaps_iff]
  have byte (other : ℕ) : Covers (.kernarg address (.int .w8 false)) other ↔ other = address := by
    simp only [covers_iff, SrcType.width?, Option.some.injEq, exists_eq_left', Width.bytes]
    omega
  simp [byte]

theorem heldBytes_free {𝕜 : Type} {launch : Ptx.Launch 𝕜} {fields : List DescriptorField} {memory : Memory} {address : ℕ}
    (free : ∀ field ∈ fields, ¬Covers field.var address) : heldBytes launch fields memory address = memory address := by
  have none_ : fields.find? (fun field => field.var.overlaps (.kernarg address (.int .w8 false))) = none :=
    List.find?_eq_none.mpr fun field member => by rw [overlaps_byte]; exact free field member
  simp only [heldBytes, none_]

theorem heldBytes_field {𝕜 : Type} {launch : Ptx.Launch 𝕜} {fields : List DescriptorField} {memory : Memory}
    (together : ∀ one ∈ fields, ∀ other ∈ fields, Together one other) {field : DescriptorField} (member : field ∈ fields)
    {number k : ℕ} (is : launch.number field.name field.byteOffset field.field = some number) (inside : Covers field.var (field.offset + k)) :
    heldBytes launch fields memory (field.offset + k) = BitVec.ofNat 8 (number / 256 ^ k) := by
  have some_ := List.find?_isSome (p := fun other : DescriptorField =>
    other.var.overlaps (.kernarg (field.offset + k) (.int .w8 false))).mpr ⟨field, member, (overlaps_byte ..).mpr inside⟩
  obtain ⟨first, found⟩ := Option.isSome_iff_exists.mp some_
  have keyed := List.find?_some found
  have covers := (overlaps_byte ..).mp keyed
  obtain ⟨⟨name, place, kind⟩, offset⟩ := (together first (List.mem_of_find?_eq_some found) field member).shared _ covers inside
  simp only [heldBytes, found, name, place, kind, is, Option.getD_some, offset, Nat.add_sub_cancel_left]

/-- The value of a field of a descriptor, for a variable of a type that it can have. -/
theorem field_value {𝕜 : Type} [Field 𝕜] {target : Target} {json : Json} {descriptor : DescriptorField}
    (reads : ReadsDescriptor target json descriptor) {launch : Ptx.Launch 𝕜} {number : ℕ}
    (is : launch.number descriptor.name descriptor.byteOffset descriptor.field = some number) :
    launch.value (.descriptor descriptor.name descriptor.byteOffset descriptor.field descriptor.type) =
      some (fieldValue descriptor.argument number) := by
  have has := reads.has
  have argument := reads.argument
  obtain ⟨name, byteOffset, field, offset, type, held⟩ := descriptor
  cases has with
  | base known =>
    obtain ⟨map, found, rfl⟩ := Option.map_eq_some_iff.mp is
    cases argument with
    | base => simp only [Ptx.Launch.value, found, Option.map_some, fieldValue]
    | given other => exact absurd rfl other
    | other other => exact absurd rfl other
  | @stride k elementBytes some_ _ known =>
    obtain ⟨width, signed, rfl⟩ := count_type argument (by simp)
    change launch.count name byteOffset (.stride k elementBytes) = some number at is
    simp only [Ptx.Launch.value, is, Option.map_some, fieldValue]
    rfl
  | dim k known =>
    obtain ⟨width, signed, rfl⟩ := count_type argument (by simp)
    change launch.count name byteOffset (.dim k) = some number at is
    simp only [Ptx.Launch.value, is, Option.map_some, fieldValue]
    rfl

/-- A variable with a PTX value gets that value where it is placed, so `Passes` holds for it. -/
theorem passes_descriptor {𝕜 : Type} [Field 𝕜] {placement : Placement} {launch : Ptx.Launch 𝕜} {L : Dispatch} {name : String}
    {offset place : ℕ} {field : Ptx.Field} {type held : SrcType}
    (placed : (Ptx.Var.descriptor name offset field type).place placement = some (.kernarg place held))
    (value : launch.value (.descriptor name offset field type) = argumentValue L place held) :
    PassesVar placement launch L (.descriptor name offset field type) := by
  cases field with
  | base =>
    cases type with
    | pointer target =>
      simp only [Ptx.Var.place, Option.map_eq_some_iff] at placed
      obtain ⟨_, is, same⟩ := placed
      cases same
      simp only [PassesVar, is, Option.bind_some]
      exact value
    | _ => trivial
  | stride k elementBytes =>
    cases elementBytes with
    | zero => cases placed
    | succ =>
      simp only [Ptx.Var.place, Option.map_eq_some_iff] at placed
      obtain ⟨_, is, same⟩ := placed
      cases same
      simp only [PassesVar, is, Option.bind_some]
      exact value
  | dim k =>
    simp only [Ptx.Var.place, Option.map_eq_some_iff] at placed
    obtain ⟨_, is, same⟩ := placed
    cases same
    simp only [PassesVar, is, Option.bind_some]
    exact value

/-- Two variables of one name that have the same value, each in its launch, add the same names and have the same type. The first is
none of the launch. -/
structure Alike {𝕜 : Type} [RatCast 𝕜] (own launch : Ptx.Launch 𝕜) (first second : String × Ptx.Var) : Prop where
  name : first.1 = second.1
  value : own.value first.2 = launch.value second.2
  elements : ptxElementNames first = ptxElementNames second
  type : first.2.type? = second.2.type?
  other : ∀ kind, first.2 ≠ .launch kind

theorem lookup_alike {𝕜 : Type} [RatCast 𝕜] {own launch : Ptx.Launch 𝕜} {first second : List (String × Ptx.Var)}
    (alike : List.Forall₂ (Alike own launch) first second) (name : String) :
    (∃ a b, first.lookup name = some a ∧ second.lookup name = some b ∧ own.value a = launch.value b ∧ ∀ kind, a ≠ .launch kind) ∨
      first.lookup name = none ∧ second.lookup name = none := by
  induction alike with
  | nil => exact .inr ⟨rfl, rfl⟩
  | @cons a b _ _ same _ known =>
    obtain ⟨own, a⟩ := a
    obtain ⟨_, b⟩ := b
    obtain ⟨rfl, value, _, _, other⟩ := same
    simp only [List.lookup_cons]
    cases name == own with
    | true => exact .inl ⟨a, b, rfl, rfl, value, other⟩
    | false => exact known

theorem elements_alike {𝕜 : Type} [RatCast 𝕜] {own launch : Ptx.Launch 𝕜} {first second : List (String × Ptx.Var)}
    (alike : List.Forall₂ (Alike own launch) first second) :
    first.flatMap ptxElementNames = second.flatMap ptxElementNames := by
  induction alike with
  | nil => rfl
  | cons same _ known => rw [List.flatMap_cons, List.flatMap_cons, same.elements, known]

/-- The bindings of both lists have variables of one value under a name, or the same variable, which a pointer or the launch adds. -/
theorem bindings_alike {𝕜 : Type} [RatCast 𝕜] {own launch : Ptx.Launch 𝕜} {first second : List (String × Ptx.Var)}
    (alike : List.Forall₂ (Alike own launch) first second) (name : String) :
    (∃ a b, ptxBinding first name = some a ∧ ptxBinding second name = some b ∧ own.value a = launch.value b ∧ ∀ kind, a ≠ .launch kind) ∨
      ptxBinding first name = ptxBinding second name ∧ ∀ var, ptxBinding second name = some var → var.type? = none := by
  have split_ (vars : List (String × Ptx.Var)) : ptxBinding vars name =
      (vars.lookup name).or (((vars.flatMap ptxElementNames) ++ ptxLaunchNames).lookup name) := by
    simp [ptxBinding, List.lookup_append, Option.or_assoc]
  rw [split_, split_, elements_alike alike]
  rcases lookup_alike alike name with ⟨a, b, isA, isB, rest⟩ | ⟨isA, isB⟩
  · exact .inl ⟨a, b, by rw [isA]; rfl, by rw [isB]; rfl, rest⟩
  · refine .inr ⟨by rw [isA, isB], fun var is => ?_⟩
    rw [isB, Option.none_or] at is
    by_contra typed
    have bound : ptxBinding ((name, var) :: second) name = some var := by simp [ptxBinding]
    obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp is
    have member : (name, var) ∈ second.flatMap ptxElementNames ++ ptxLaunchNames := by rw [same]; simp
    exact added_untyped member typed

/-- Without the extents of a cluster, a file has the same variable for every name but those. -/
theorem without_cluster {placement : Placement} {vars : List (String × Ptx.Var)} {bound : List (String × SrcVar)}
    (placedAs : PlacedAs placement vars bound) (types : ∀ var ∈ vars, ∀ type, var.2.type? = some type → PtxWritten type) {name : String}
    (other : ∀ axis, ptxBinding vars name ≠ some (.launch (.cluster axis))) :
    Binding.ofVars bound name = Binding.ofVars (bound ++ clusterVars placement) name := by
  have none_ : (clusterVars placement).flatMap elementVars = [] := rfl
  simp only [Binding.ofVars, List.flatMap_append, none_, List.append_nil, List.lookup_append]
  by_cases named : name ∈ ["clusterDim.x", "clusterDim.y", "clusterDim.z"]
  · cases found : bound.lookup name with
    | some => simp
    | none =>
      exfalso
      have own := (placedAs.lookup name).2
      have elements := ((placedAs.elements types).lookup name).2
      rw [element_not_cluster named] at elements
      rw [found] at own
      have noVar : vars.lookup name = none := by simpa using own
      have noElement : (vars.flatMap ptxElementNames).lookup name = none := by simpa using elements
      simp only [ptxBinding, List.lookup_append, noVar, noElement, Option.none_or] at other
      simp only [List.mem_cons, List.not_mem_nil, or_false] at named
      rcases named with rfl | rfl | rfl
      · exact other .x rfl
      · exact other .y rfl
      · exact other .z rfl
  · have absent : (clusterVars placement).lookup name = none := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at named
      simp [clusterVars, List.lookup_cons, beq_eq_false_iff_ne.mpr, named]
    simp [absent]

/-- The entry's own variable, of no parameter's name, against one that it stands for. -/
theorem standsFor_same {target : Target} {json : Json} {var : Ptx.Var} (stands : StandsFor target json var) :
    (standsFor target json = var ∧ (∀ name offset type, var ≠ .param name offset type) ∧ ∀ kind, var ≠ .launch kind) ∨ ∃ name place offset type, var = .param name place type ∧
      standsFor target json = .param "" offset type ∧ ReadsVar target json (.kernarg offset type) := by
  have constant {read : SrcVar} (reads : ReadsVar target json read) (other : ∀ offset type, read ≠ .kernarg offset type) :
      descriptorOf target json = none := by
    unfold descriptorOf
    rw [(read_var_exact ..).mpr reads]
    cases read with
    | kernarg offset type => exact absurd rfl (other offset type)
    | _ => rfl
  cases stands with
  | descriptor is => exact .inl ⟨by simp only [standsFor, (descriptor_iff ..).mpr is], by simp, by simp⟩
  | @argument name place offset type plain reads =>
    right
    have none_ : descriptorOf target json = none := by
      rw [Option.eq_none_iff_forall_ne_some]
      intro descriptor is
      obtain ⟨map, member, _⟩ := ((descriptor_iff ..).mp is).1.map
      exact plain map member
    exact ⟨name, place, offset, type, rfl, by simp only [standsFor, none_, (read_var_exact ..).mpr reads], reads⟩
  | compileTime reads =>
    exact .inl ⟨by simp only [standsFor, constant reads (by simp), (read_var_exact ..).mpr reads], by simp, by simp⟩
  | compileTimeReal reads =>
    exact .inl ⟨by simp only [standsFor, constant reads (by simp), (read_var_exact ..).mpr reads], by simp, by simp⟩
  | compileTimeString reads =>
    exact .inl ⟨by simp only [standsFor, constant reads (by simp), (read_var_exact ..).mpr reads], by simp, by simp⟩

/-- Every variable of a file that is read lies in the arguments. -/
theorem entries_lie {target : Target} {args : List Launch.Arg} {sources : List (String × Json)} {values : List (String × SrcVar)}
    (each : List.Forall₂ (fun source bound => bound.1 = source.1 ∧ ReadsVar target source.2 bound.2 ∧ LiesIn args bound.2) sources values) :
    ∀ source ∈ sources, ∀ read, ReadsVar target source.2 read → LiesIn args read := by
  induction each with
  | nil => simp
  | cons first _ known =>
    intro source member read isRead
    rcases List.mem_cons.mp member with rfl | member
    · rw [reads_unique isRead first.2.1]; exact first.2.2
    · exact known source member read isRead

/-- The ABI allows a dispatch with other bytes in the explicit arguments. -/
theorem legal_arguments {abi : Abi} {start : Dispatch} {args : List Launch.Arg} {kernarg : Memory} (legal : start.Legal abi)
    (apart : ∀ hidden ∈ abi.hidden, ∀ arg ∈ args,
      hidden.2 + (match hidden.1 with | .blockCount _ => 4 | _ => 2) ≤ arg.offset ∨ arg.offset + arg.size ≤ hidden.2)
    (same : ∀ address, (∀ arg ∈ args, address < arg.offset ∨ arg.offset + arg.size ≤ address) → kernarg address = start.kernarg address) :
    ({ start with kernarg := kernarg } : Dispatch).Legal abi := by
  refine ⟨legal.groups, legal.groupSize, ?_, legal.aligned, legal.addressable, legal.preload, fun hidden member => ?_⟩
  · have words : (abi.userWords { start with kernarg := kernarg } .preloading).length = (abi.userWords start .preloading).length := by
      simp [Abi.userWords, Abi.preloadWords, Abi.pointerWords]
    exact ⟨words.trans legal.userSgprs.1, legal.userSgprs.2⟩
  · obtain ⟨inside, value⟩ := legal.hidden hidden member
    obtain ⟨kind, place⟩ := hidden
    refine ⟨inside, Eq.trans ?_ value⟩
    refine loadNat_congr (memory := kernarg) (other := start.kernarg) fun k small => same _ fun arg isArg => ?_
    have apart := apart _ member arg isArg
    cases kind <;> simp only at apart small <;> omega

/-- An address in a variable of the file is in an argument. -/
theorem covered_argument {args : List Launch.Arg} {read : SrcVar} {address : ℕ} (lies : LiesIn args read) (covers : Covers read address) :
    ¬∀ arg ∈ args, address < arg.offset ∨ arg.offset + arg.size ≤ address := by
  cases read with
  | kernarg offset type =>
    obtain ⟨bytes, stored, arg, isArg, before, after⟩ := lies
    obtain ⟨bytes', stored', inside, below⟩ := covers
    rw [stored] at stored'
    cases stored'
    intro outside
    have := outside arg isArg
    omega
  | _ => exact covers.elim

theorem ptx_launch_expected : PtxLaunchExpected := by
  intro 𝕜 _ target args json kernel entry written binding vars launch start given object read stands types asked
  obtain ⟨entry', written', bound, given', object', reads, one, cluster, extents, rfl⟩ :=
    ((binding_file_exact target args json kernel).1 binding).mp read
  have sameEntry := (kernel_entry_iff ..).mpr given
  rw [(kernel_entry_iff ..).mpr given'] at sameEntry
  cases sameEntry
  rw [object] at object'
  cases object'
  let fields := written.toList.filterMap fun source => descriptorOf target source.2
  have isField {field : DescriptorField} : field ∈ fields ↔ ∃ source ∈ written.toList, IsDescriptor target source.2 field := by
    simp only [fields, List.mem_filterMap, descriptor_iff]
  have together : ∀ one ∈ fields, ∀ other ∈ fields, Together one other := by
    intro first isFirst second isSecond
    obtain ⟨source, member, first⟩ := isField.mp isFirst
    obtain ⟨other, listed, second⟩ := isField.mp isSecond
    exact (one source member other listed _ first).1 _ second
  let kernarg := heldBytes launch fields start.kernarg
  let L : Dispatch := { start with kernarg := kernarg }
  have free (address : ℕ) (outside : ∀ source ∈ written.toList, ∀ descriptor, IsDescriptor target source.2 descriptor →
      ¬Covers descriptor.var address) : kernarg address = start.kernarg address :=
    heldBytes_free fun field member => by
      obtain ⟨source, listed, is⟩ := isField.mp member
      exact outside source listed field is
  have lies := entries_lie reads
  refine ⟨kernarg, free, ?_, ?_⟩
  · intro abi legal apart
    exact legal_arguments legal apart fun address outside => free address fun source listed descriptor is covers =>
      covered_argument (lies source listed _ is.2) covers outside
  intro name blocks clusters
  obtain ⟨extent, isExtent⟩ : ∃ extent : Extent, cluster = [("clusterDim.x", .compileTime extent.x),
      ("clusterDim.y", .compileTime extent.y), ("clusterDim.z", .compileTime extent.z)] ∨ cluster = [] := by
    cases extents with
    | none => exact ⟨launch.cluster, .inr rfl⟩
    | @given _ x y z => exact ⟨⟨x, y, z⟩, .inl rfl⟩
  let own := written.toList.map fun source => (source.1, standsFor target source.2)
  let placement := placementOf target written.toList extent
  let launch' : Ptx.Launch 𝕜 :=
    { param := fun _ offset type => argumentValue L offset type
      descriptor := launch.descriptor, grid := L.groups, block := some L.groupSize, cluster := extent, gridId := L.dispatchId.toNat }
  have read_ := entries_read (reads.imp fun _ _ held => held.2.1)
  have placedAs : PlacedAs placement own bound := placed_map (reads.imp fun _ _ held => ⟨held.1, held.2.1⟩)
    fun source member read reads => (entry_placed one extent member reads).2
  have kept {offset : ℕ} {type : SrcType} {source : String × Json} (listed : source ∈ written.toList)
      (lacks : Lacks source.2 "tensorMap") (reads : ReadsVar target source.2 (.kernarg offset type)) :
      argumentValue (𝕜 := 𝕜) L offset type = argumentValue start offset type := by
    simp only [argumentValue, MemRead.load]
    cases wide : type.width? with
    | none => rfl
    | some width =>
      simp only [Option.bind_some]
      congr 1
      refine loadNat_congr fun k small => free _ fun other member descriptor is covers => ?_
      exact (one other member source listed _ is).2 offset type lacks reads _ covers
        ((covers_iff ..).mpr ⟨width, wide, by omega, by omega⟩)
  have alike : List.Forall₂ (Alike launch' launch) own vars := by
    have both : ∀ {sources : List (String × Json)} {vars : List (String × Ptx.Var)}, (∀ source ∈ sources, source ∈ written.toList) →
        List.Forall₂ (fun source var => var.1 = source.1 ∧ StandsFor target source.2 var.2) sources vars →
        List.Forall₂ (fun source var => ∀ name place type offset, var.2 = Ptx.Var.param name place type →
          ReadsVar target source.2 (.kernarg offset type) → launch.param name place type = argumentValue start offset type) sources vars →
        List.Forall₂ (Alike launch' launch) (sources.map fun source => (source.1, standsFor target source.2)) vars := by
      intro sources vars listed stands plain
      induction stands with
      | nil => exact .nil
      | @cons source var _ _ same _ known =>
        obtain ⟨name, var⟩ := var
        obtain ⟨rfl, stands⟩ := same
        cases plain with
        | cons value plain =>
          refine .cons ?_ (known (fun source member => listed source (List.mem_cons_of_mem _ member)) plain)
          rcases standsFor_same stands with ⟨is, noParam, noLaunch⟩ | ⟨param, place, offset, type, rfl, is, reads⟩
          · simp only at is noParam noLaunch
            refine ⟨rfl, ?_, by simp only [is], by simp only [is], by simpa only [is] using noLaunch⟩
            simp only [is]
            cases var with
            | param name offset type => exact absurd rfl (noParam name offset type)
            | launch kind => exact absurd rfl (noLaunch kind)
            | descriptor name offset field type => cases field <;> cases type <;> rfl
            | _ => rfl
          · have lacks : Lacks source.2 "tensorMap" := by
              cases stands with
              | argument plain => exact plain
            refine ⟨rfl, ?_, by simp only [is]; cases type <;> rfl, by simp only [is]; rfl, by simp only [is]; simp⟩
            simp only [is]
            exact (kept (listed source List.mem_cons_self) lacks reads).trans (value _ _ _ _ rfl reads).symm
    exact both (fun _ member => member) stands asked.plain
  have ownTypes : ∀ var ∈ own, ∀ type, var.2.type? = some type → PtxWritten type := by
    have all : ∀ {first second : List (String × Ptx.Var)}, List.Forall₂ (Alike launch' launch) first second →
        (∀ var ∈ second, ∀ type, var.2.type? = some type → PtxWritten type) →
        ∀ var ∈ first, ∀ type, var.2.type? = some type → PtxWritten type := by
      intro first second each types
      induction each with
      | nil => simp
      | @cons a b _ _ same _ known =>
        intro var member type typed
        rcases List.mem_cons.mp member with rfl | member
        · exact types b List.mem_cons_self type (by rw [← same.type]; exact typed)
        · exact known (fun var member => types var (List.mem_cons_of_mem _ member)) var member type typed
    exact all alike types
  have passes : Passes (ptxBinding own) placement launch' L := by
    intro name var isBound
    cases var with
    | param param offset type => rfl
    | descriptor param offset field type =>
      obtain ⟨source, listed, same⟩ := List.mem_map.mp (bound_in_file isBound (by simp [Ptx.Var.type?]))
      have is := (Prod.mk.inj same).2
      have descriptor : ∃ descriptor, IsDescriptor target source.2 descriptor ∧
          Ptx.Var.descriptor descriptor.name descriptor.byteOffset descriptor.field descriptor.type = .descriptor param offset field type := by
        unfold standsFor at is
        split at is
        · exact ⟨_, (descriptor_iff ..).mp ‹_›, is⟩
        all_goals cases is
      obtain ⟨descriptor, isDescriptor, same⟩ := descriptor
      obtain ⟨number, known, holds⟩ := asked.fields source listed descriptor isDescriptor
      rw [← same]
      refine passes_descriptor (descriptor_placed one extent listed isDescriptor) ?_
      have isIn : descriptor ∈ fields := isField.mpr ⟨source, listed, isDescriptor⟩
      have value := field_value (launch := launch') isDescriptor.1 known
      refine value.trans (load_held holds fun width wide k small => ?_).symm
      exact heldBytes_field together isIn known ((covers_iff ..).mpr ⟨width, wide, by omega, by omega⟩)
    | launch var => cases var <;> rfl
    | _ => trivial
  have placed : Binding.ofVars (bound ++ clusterVars placement) = Binding.ofPtx placement (ptxBinding own) :=
    ptx_file_expected placement own _ ownTypes (by unfold placeVars; rw [placedAs.mapM]; rfl)
  have values : srcVar (𝕜 := 𝕜) (Binding.ofPtx placement (ptxBinding own)) L name = (ptxBinding own name).bind launch'.value :=
    ptx_values_expected _ placement launch' L passes name
  rw [← placed] at values
  have sameBinding : Binding.ofVars (bound ++ cluster) name = Binding.ofVars (bound ++ clusterVars placement) name := by
    rcases isExtent with rfl | rfl
    · rfl
    · rw [List.append_nil]
      refine without_cluster placedAs ownTypes fun axis is => ?_
      have isPtx : ptxBinding vars name = some (.launch (.cluster axis)) := by
        rcases bindings_alike alike name with ⟨a, b, isA, _, _, other⟩ | ⟨same, _⟩
        · rw [isA] at is; cases is; exact absurd rfl (other _)
        · rw [← same]; exact is
      have same := (read_cluster_iff ..).mpr (clusters axis isPtx)
      rw [(read_cluster_iff ..).mpr extents] at same
      cases same
  have sameValue : srcVar (𝕜 := 𝕜) (boundName (bound ++ cluster)) L name = srcVar (Binding.ofVars (bound ++ clusterVars placement)) L name := by
    rw [← show Binding.ofVars (bound ++ cluster) = boundName (bound ++ cluster) from funext (bound_names_expected _)]
    unfold srcVar
    rw [sameBinding]
  refine sameValue.trans (values.trans ?_)
  rcases bindings_alike alike name with ⟨a, b, isA, isB, same, _⟩ | ⟨same, untyped⟩
  · rw [isA, isB]; exact same
  · rw [same]
    cases is : ptxBinding vars name with
    | none => rfl
    | some var =>
      simp only [Option.bind_some]
      cases var with
      | param => exact absurd (untyped _ is) (by simp [Ptx.Var.type?])
      | descriptor => exact absurd (untyped _ is) (by simp [Ptx.Var.type?])
      | launch kind =>
        cases kind with
        | grid axis => simp only [Ptx.Launch.value, asked.grid, launch', L]
        | block axis =>
          cases known : launch.block with
          | none => exact absurd known (blocks axis is)
          | some extent => simp only [Ptx.Launch.value, known, asked.block extent known, Option.map_some, launch', L]
        | cluster axis =>
          have same := (read_cluster_iff ..).mpr (clusters axis is)
          rw [(read_cluster_iff ..).mpr extents] at same
          rcases isExtent with rfl | rfl
          · simp only [Except.ok.injEq, List.cons.injEq, Prod.mk.injEq, true_and, SrcVar.compileTime.injEq, Nat.cast_inj, and_true] at same
            obtain ⟨x, y, z⟩ := same
            have whole : extent = launch.cluster := by
              cases extent; cases known : launch.cluster; simp_all
            simp only [Ptx.Launch.value, launch', whole]
          · cases same
        | gridId => simp only [Ptx.Launch.value, asked.gridId, launch', L]
      | _ => rfl

theorem plain_bytes_expected : PlainBytesExpected := by
  intro 𝕜 _ L block offset source type number same address covers
  obtain ⟨width, wide, above, below⟩ := (covers_iff ..).mp covers
  have codes : loadNat L.kernarg offset width.bytes = loadNat block source width.bytes := by
    have one := loadNat_small L.kernarg offset width.bytes
    have two := loadNat_small block source width.bytes
    simp only [argumentValue, MemRead.load, wide, Option.bind_some] at same
    cases type with
    | float format => exact absurd rfl (number format)
    | int bits signed =>
      cases wide
      cases signed with
      | false => simpa [SrcType.decode] using same
      | true =>
        simp only [SrcType.decode, Option.some.injEq, SrcValue.int.injEq] at same
        cases width <;> simp only [Width.bits, Width.bytes] at one two same ⊢ <;> norm_num at one two same <;> split_ifs at same <;> omega
    | bool => simpa [SrcType.decode] using same
    | pointer => simpa [SrcType.decode] using same
  have byte := loadNat_bytes codes (address - offset) (by omega)
  rwa [show offset + (address - offset) = address by omega] at byte

theorem ptx_arguments_expected : PtxArgumentsExpected := by
  intro 𝕜 _ target args json kernel entry written binding vars launch start block first given object read stands types same passed
  obtain ⟨entry', written', bound, given', object', reads, -⟩ := ((binding_file_exact target args json kernel).1 binding).mp read
  have sameEntry := (kernel_entry_iff ..).mpr given
  rw [(kernel_entry_iff ..).mpr given'] at sameEntry
  cases sameEntry
  rw [object] at object'
  cases object'
  have lies := entries_lie reads
  let pairs := written.toList.zip vars
  let taken (address byte : ℕ) : Prop := ∃ pair ∈ pairs, Takes target first pair address byte
  let kernarg : Memory := fun address => open Classical in
    if known : ∃ byte, taken address byte then block known.choose else start.kernarg address
  have copied {address byte : ℕ} (takes : taken address byte) : kernarg address = block byte := by
    have known : ∃ byte, taken address byte := ⟨byte, takes⟩
    simp only [kernarg, dite_eq_left known]
    obtain ⟨one, isOne, takesOne⟩ := known.choose_spec
    obtain ⟨other, isOther, takesOther⟩ := takes
    exact passed.agree one isOne other isOther address _ _ takesOne takesOther
  have kept {address : ℕ} (outside : ∀ source ∈ written.toList, ∀ read, ReadsVar target source.2 read → ¬Covers read address) :
      kernarg address = start.kernarg address := by
    refine dite_eq_right ?_
    rintro ⟨byte, ⟨source, var⟩, member, name, place, type, offset, _, _, reads, _, covers, _⟩
    exact outside source (List.of_mem_zip member).1 _ reads covers
  let middle : Dispatch := { start with kernarg := kernarg }
  have plain : List.Forall₂ (fun source var => ∀ name place type offset, var.2 = Ptx.Var.param name place type →
      ReadsVar target source.2 (.kernarg offset type) → launch.param name place type = argumentValue middle offset type)
      written.toList vars := by
    refine List.forall₂_iff_zip.mpr ⟨stands.length_eq, fun {source var} member name place type offset isParam reads => ?_⟩
    obtain ⟨begin_, begins, value⟩ := passed.value var (List.of_mem_zip member).2 name place type isParam
    rw [value]
    simp only [argumentValue, MemRead.load]
    cases wide : type.width? with
    | none => rfl
    | some width =>
      simp only [Option.bind_some]
      congr 1
      refine loadNat_congr fun k small => (copied ⟨(source, var), member, name, place, type, offset, begin_, isParam, reads, begins,
        (covers_iff ..).mpr ⟨width, wide, by omega, by omega⟩, ?_⟩).symm
      omega
  obtain ⟨last, free, legal, values⟩ := ptx_launch_expected target args json kernel entry written binding vars launch middle given object
    read stands types { same with plain := plain }
  refine ⟨last, fun address outside => (free address fun source listed descriptor is covers => ?_).trans (kept outside),
    fun abi allowed apart => legal abi ?_ apart, values⟩
  · exact outside source listed _ is.2 covers
  · exact legal_arguments allowed apart fun address outside => kept fun source listed read reads covers =>
      covered_argument (lies source listed _ reads) covers outside

theorem ptx_types_written_expected : PtxTypesWrittenExpected := by
  intro target type written
  have exists_ : ∃ json, WrittenAs target json type := by
    induction written with
    | float known =>
      simp only [ptxFormats, List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨_, .float (name := "f16") (by simp [formatNames])⟩
      · exact ⟨_, .float (name := "bf16") (by simp [formatNames])⟩
      · exact ⟨_, .float (name := "f32") (by simp [formatNames])⟩
      · exact ⟨_, .float (name := "f64") (by simp [formatNames])⟩
      · exact ⟨_, .float (name := "e4m3fn") (by simp [formatNames])⟩
      · exact ⟨_, .float (name := "e5m2ocp") (by simp [formatNames])⟩
    | int width signed => exact ⟨_, .int width signed⟩
    | bool => exact ⟨_, .bool⟩
    | pointer _ known =>
      obtain ⟨json, known⟩ := known
      exact ⟨_, .pointer known⟩
  obtain ⟨json, known⟩ := exists_
  exact ⟨json, known, fun offset => (read_var_expected target).1 offset json type known⟩

theorem ptx_field_written_expected : PtxFieldWrittenExpected := by
  intro target name byteOffset offset field type has
  have known : PtxWritten type := by cases has with | base known => exact .pointer known | stride _ _ known => exact known | dim _ known => exact known
  obtain ⟨json, written, _⟩ := ptx_types_written_expected target type known
  have reads := (read_type_exact ..).mp (read_type_expected target json type written)
  have wide : ReadsType target (.mkObj [("int", .mkObj [("width", .num 64), ("signed", .bool false)])]) (.int .w64 false) :=
    .int .w64 false (fun _ member => by cases member) (fun _ member => by cases member) rfl rfl rfl
  have lacks {json : Json} {field message : String} (missing : json.getObjVal? field = .error message) := lacks_error missing
  let map : Json := .mkObj [("param", .str name), ("byteOffset", .num byteOffset)]
  cases has with
  | base target_ =>
    have is : ReadsDescriptor target (.mkObj [("tensorMap", map), ("field", .str "base"), ("kernarg", .num offset), ("srcType", json)])
        ⟨name, byteOffset, .base, offset, _, _⟩ :=
      ⟨⟨map, rfl, rfl, rfl⟩, ⟨_, rfl, .base rfl⟩, rfl, ⟨json, rfl, reads⟩, .base target_, .base _ (lacks rfl)⟩
    exact ⟨_, is, .tensorMap (lacks rfl) (fun _ member => by cases member) (fun _ member => by cases member) is⟩
  | @stride k elementBytes some_ _ known =>
    have is : ReadsDescriptor target (.mkObj [("tensorMap", map), ("field", .mkObj [("stride", .num k), ("elementBytes", .num elementBytes)]),
        ("kernarg", .num offset), ("srcType", json), ("kernargType", .mkObj [("int", .mkObj [("width", .num 64), ("signed", .bool false)])])])
        ⟨name, byteOffset, .stride k elementBytes, offset, type, .int .w64 false⟩ :=
      ⟨⟨map, rfl, rfl, rfl⟩, ⟨_, rfl, .stride k elementBytes (lacks rfl) rfl rfl⟩, rfl, ⟨json, rfl, reads⟩, .stride k some_ known,
        .given (by simp) rfl _ _ wide⟩
    exact ⟨_, is, .tensorMap (lacks rfl) (fun _ member => by cases member) (fun _ member => by cases member) is⟩
  | dim k known =>
    have is : ReadsDescriptor target (.mkObj [("tensorMap", map), ("field", .mkObj [("dim", .num k)]),
        ("kernarg", .num offset), ("srcType", json), ("kernargType", .mkObj [("int", .mkObj [("width", .num 64), ("signed", .bool false)])])])
        ⟨name, byteOffset, .dim k, offset, type, .int .w64 false⟩ :=
      ⟨⟨map, rfl, rfl, rfl⟩, ⟨_, rfl, .dim k rfl⟩, rfl, ⟨json, rfl, reads⟩, .dim k known, .given (by simp) rfl _ _ wide⟩
    exact ⟨_, is, .tensorMap (lacks rfl) (fun _ member => by cases member) (fun _ member => by cases member) is⟩

theorem holds_example : HoldsExample := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Holds, Width.bits, Width.bytes]

theorem ptx_example_expected : PtxExampleExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end AMDGPU.Lowering.Contract
