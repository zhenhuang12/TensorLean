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

/-- A variable with a type is one of the file. -/
theorem bound_in_file {vars : List (String × Ptx.Var)} {name : String} {var : Ptx.Var}
    (bound : ptxBinding vars name = some var) (typed : var.type? ≠ none) : (name, var) ∈ vars := by
  obtain ⟨before, after, same, _⟩ := List.lookup_eq_some_iff.mp bound
  have member : (name, var) ∈ vars ++ vars.flatMap ptxElementNames ++ ptxLaunchNames := by rw [same]; simp
  simp only [List.mem_append, List.mem_flatMap] at member
  rcases member with (member | ⟨⟨_, source⟩, _, named⟩) | named
  · exact member
  · exfalso
    unfold ptxElementNames at named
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
  · exfalso
    simp only [ptxLaunchNames, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at named
    rcases named with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact typed rfl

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
      match type.counted with
      | .int width signed => some ⟨descriptor.offset, width, signed⟩
      | _ => none
    cluster }

theorem descriptor_placed {target : Target} {written : List (String × Json)} (one : OneArgument target written) (cluster : Extent)
    {source : String × Json} (member : source ∈ written) {descriptor : DescriptorField}
    (is : IsDescriptor target source.2 descriptor) :
    (Ptx.Var.descriptor descriptor.name descriptor.byteOffset descriptor.field descriptor.type).place
      (placementOf target written cluster) = some (.kernarg descriptor.offset descriptor.argument) := by
  have found (type : Option SrcType) (own : ∀ given, type = some given → descriptor.type = given)
      (kept : descriptor.field = .base ∨ type = some descriptor.type) :
      ∃ first, (written.filterMap fun source => descriptorOf target source.2).find? (fun other =>
        decide (other.name = descriptor.name ∧ other.byteOffset = descriptor.byteOffset ∧ other.field = descriptor.field ∧
          ∀ given, type = some given → other.type = given)) = some first ∧ first.offset = descriptor.offset := by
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
    exact ⟨first, found, one other listed source member _ _ ((descriptor_iff ..).mp isFirst) is name place field
      (kept.imp (fun base => field.trans base) fun same => typed _ same)⟩
  obtain ⟨name, byteOffset, kind, place, type⟩ := descriptor
  have argument := is.1.argument
  have whole := found none (by simp)
  have typed := found (some type) (by simp) (.inr rfl)
  simp only at whole typed argument ⊢
  have counted : ∃ width signed, type.counted = .int width signed := by cases type <;> exact ⟨_, _, rfl⟩
  obtain ⟨width, signed, counted⟩ := counted
  cases argument with
  | base known =>
    obtain ⟨first, found, offset⟩ := whole (.inl rfl)
    simp only [Ptx.Var.place, placementOf, found, Option.map_some, offset, DescriptorField.argument]
  | @stride k elementBytes some_ _ known =>
    obtain ⟨first, found, offset⟩ := typed
    obtain ⟨bytes, rfl⟩ := Nat.exists_eq_succ_of_ne_zero some_
    simp only [Ptx.Var.place, placementOf, found, Option.bind_some, counted, Option.map_some, offset, DescriptorField.argument]
  | dim k known =>
    obtain ⟨first, found, offset⟩ := typed
    simp only [Ptx.Var.place, placementOf, found, Option.bind_some, counted, Option.map_some, offset, DescriptorField.argument]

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
    | tensorMap first second third is argument =>
      obtain rfl := (argument_iff is.argument _).mp argument
      have other := (descriptor_iff ..).mpr ⟨is, .tensorMap first second third is argument⟩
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
    have argument := is.1.argument
    obtain ⟨_, _, field, _, type⟩ := descriptor
    simp only at argument ⊢
    cases argument with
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

theorem ptx_example_expected : PtxExampleExpected := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

end AMDGPU.Lowering.Contract
