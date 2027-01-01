import AMDGPU.Lowering.Contract.PtxBinding
import Spec.Lowering.Lower

/-!
`AMDGPU.Lowering.Ptx.Var`, its values and its names are those of `Spec.Lowering.Binding`. With `ptx_values_expected` the AMDGPU
binding of a PTX kernel's variables gives each of them its PTX value.

`PtxVar.Written` is what the readers of a PTX binding file give: no integer of 128 bits, and the registers of `launchVars` only.
-/

open PtxSem.Semantics (Dim3)
open Spec.Numerics (FloatFormat)

namespace AMDGPU.Lowering.Ptx

variable {𝕜 : Type}

/-! ### Types and variables -/

def width : Width → PtxSem.Semantics.Width
  | .w8 => .w8 | .w16 => .w16 | .w32 => .w32 | .w64 => .w64

def type : SrcType → Spec.Lowering.SrcType
  | .float format => .float format
  | .int bits signed => .int (width bits) signed
  | .bool => .bool
  | .pointer target => .pointer (type target)

def field : Field → Spec.Lowering.TensorMapField
  | .base => .base
  | .stride k elementBytes => .stride k elementBytes
  | .dim k => .dim k

def register : LaunchVar → PtxSem.Semantics.SReg
  | .grid .x => .nctaidX | .grid .y => .nctaidY | .grid .z => .nctaidZ
  | .block .x => .ntidX | .block .y => .ntidY | .block .z => .ntidZ
  | .cluster .x => .clusterNctaidX | .cluster .y => .clusterNctaidY | .cluster .z => .clusterNctaidZ
  | .gridId => .gridid

def variable_ : Var → Spec.Lowering.PtxVar
  | .param name offset kind => .param name offset (type kind)
  | .descriptor name offset part kind => .tensorMap name offset (field part) (type kind)
  | .compileTime value => .compileTime value
  | .compileTimeReal value => .compileTimeReal value
  | .compileTimeString name => .compileTimeString name
  | .launch var => .sreg (register var)

def value : SrcValue 𝕜 → Spec.Lowering.SrcValue 𝕜
  | .int number => .int number
  | .real number => .real number
  | .pointer address target => .pointer address (type target)
  | .str name => .str name

/-! ### What a file can hold -/

inductive TypeWritten : Spec.Lowering.SrcType → Prop
  | float {format} (known : format ∈ [FloatFormat.fp16, .bf16, .fp32, .fp64, .e4m3fn, .e5m2]) : TypeWritten (.float format)
  | int {bits} (known : bits ≠ .w128) (signed : Bool) : TypeWritten (.int bits signed)
  | bool : TypeWritten .bool
  | pointer {target} (known : TypeWritten target) : TypeWritten (.pointer target)

def VarWritten : Spec.Lowering.PtxVar → Prop
  | .param _ _ kind | .tensorMap _ _ _ kind => TypeWritten kind
  | .sreg _ => False
  | _ => True

/-- The reader of a width never gives 128 bits. -/
theorem width_read {json : Lean.Json} {bits : PtxSem.Semantics.Width} (read : Spec.Lowering.Width.ofJson json = .ok bits) :
    bits ≠ .w128 := by
  unfold Spec.Lowering.Width.ofJson at read
  cases number : json.getNat? with
  | error => rw [number] at read; cases read
  | ok count =>
    rw [number] at read
    simp only [bind, Except.bind] at read
    split at read <;> cases read <;> decide

theorem format_read {json : Lean.Json} {format : FloatFormat} (read : Spec.Lowering.FloatFormat.ofJson json = .ok format) :
    format ∈ [FloatFormat.fp16, .bf16, .fp32, .fp64, .e4m3fn, .e5m2] := by
  unfold Spec.Lowering.FloatFormat.ofJson at read
  split at read <;> cases read <;> simp

theorem type_known {kind : Spec.Lowering.SrcType} (known : TypeWritten kind) : ∃ own, type own = kind ∧ Contract.PtxWritten own := by
  induction known with
  | float known => exact ⟨.float _, rfl, .float known⟩
  | @int bits known signed =>
    cases bits with
    | w8 => exact ⟨.int .w8 signed, rfl, .int _ _⟩
    | w16 => exact ⟨.int .w16 signed, rfl, .int _ _⟩
    | w32 => exact ⟨.int .w32 signed, rfl, .int _ _⟩
    | w64 => exact ⟨.int .w64 signed, rfl, .int _ _⟩
    | w128 => exact absurd rfl known
  | bool => exact ⟨.bool, rfl, .bool⟩
  | pointer _ known =>
    obtain ⟨own, rfl, written⟩ := known
    exact ⟨.pointer own, rfl, .pointer written⟩

theorem var_known {var : Spec.Lowering.PtxVar} (written : VarWritten var) :
    ∃ own, variable_ own = var ∧ ∀ kind, own.type? = some kind → Contract.PtxWritten kind := by
  cases var with
  | param name offset kind =>
    obtain ⟨own, rfl, known⟩ := type_known written
    exact ⟨.param name offset own, rfl, by rintro _ ⟨⟩; exact known⟩
  | tensorMap name offset part kind =>
    obtain ⟨own, rfl, known⟩ := type_known written
    refine ⟨.descriptor name offset (match part with | .base => .base | .stride k bytes => .stride k bytes | .dim k => .dim k) own, ?_,
      by rintro _ ⟨⟩; exact known⟩
    cases part <;> rfl
  | compileTime number => exact ⟨.compileTime number, rfl, by rintro _ ⟨⟩⟩
  | compileTimeReal number => exact ⟨.compileTimeReal number, rfl, by rintro _ ⟨⟩⟩
  | compileTimeString name => exact ⟨.compileTimeString name, rfl, by rintro _ ⟨⟩⟩
  | sreg => exact written.elim

/-- Every list of variables of a PTX binding file is that of a list here. -/
theorem vars_known : ∀ {vars : List (String × Spec.Lowering.PtxVar)}, (∀ var ∈ vars, VarWritten var.2) →
    ∃ own : List (String × Var), own.map (fun var => (var.1, variable_ var.2)) = vars ∧
      ∀ var ∈ own, ∀ kind, var.2.type? = some kind → Contract.PtxWritten kind
  | [], _ => ⟨[], rfl, by simp⟩
  | (name, var) :: rest, written => by
    obtain ⟨own, rfl, known⟩ := var_known (written _ List.mem_cons_self)
    obtain ⟨others, rfl, each⟩ := vars_known fun var member => written var (List.mem_cons_of_mem _ member)
    refine ⟨(name, own) :: others, rfl, fun var member => ?_⟩
    rcases List.mem_cons.mp member with rfl | member
    · exact known
    · exact each var member

/-! ### Names -/

theorem lookup_mapped (vars : List (String × Var)) (name : String) :
    (vars.map fun var => (var.1, variable_ var.2)).lookup name = (vars.lookup name).map variable_ := by
  induction vars with
  | nil => rfl
  | cons var rest known =>
    obtain ⟨own, var⟩ := var
    simp only [List.map_cons, List.lookup_cons]
    cases name == own with
    | true => rfl
    | false => exact known

theorem names_eq (vars : List (String × Var)) :
    Spec.Lowering.dtypeVars (vars.map fun var => (var.1, variable_ var.2)) =
      (vars.flatMap Contract.ptxElementNames).map fun var => (var.1, variable_ var.2) := by
  induction vars with
  | nil => rfl
  | cons var rest known =>
    unfold Spec.Lowering.dtypeVars at known ⊢
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, known]
    congr 1
    obtain ⟨name, var⟩ := var
    have number (format : FloatFormat) : (Spec.Lowering.SrcType.float format).bytes? = Contract.wholeBytes (.float format) := rfl
    cases var with
    | param param offset kind =>
      cases kind with
      | pointer target =>
        cases target with
        | float format =>
          simp only [variable_, type, Contract.ptxElementNames, number]
          cases Contract.wholeBytes (.float format) <;> rfl
        | int bits => cases bits <;> rfl
        | _ => rfl
      | _ => rfl
    | descriptor param offset part kind =>
      cases part with
      | base =>
        cases kind with
        | pointer target =>
          cases target with
          | float format =>
            simp only [variable_, type, field, Contract.ptxElementNames, number]
            cases Contract.wholeBytes (.float format) <;> rfl
          | int bits => cases bits <;> rfl
          | _ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl

/-- The binding that `Spec.Lowering.Binding.ofJson` makes of the variables of a file. -/
theorem binding_eq (vars : List (String × Var)) (name : String) :
    let written := vars.map fun var => (var.1, variable_ var.2)
    (written ++ Spec.Lowering.dtypeVars written ++ Spec.Lowering.launchVars).lookup name =
      (Contract.ptxBinding vars name).map variable_ := by
  intro written
  have launch : Spec.Lowering.launchVars = Contract.ptxLaunchNames.map fun var => (var.1, variable_ var.2) := rfl
  rw [names_eq, launch, ← List.map_append, ← List.map_append, lookup_mapped]
  rfl

/-! ### Values -/

def extent (size : Dim3) : Extent := ⟨size.x, size.y, size.z⟩

/-- The value of a PTX pointer to a type without 128-bit integers. -/
noncomputable def ownType (kind : Spec.Lowering.SrcType) : Option SrcType :=
  open Classical in if known : ∃ own, type own = kind then some known.choose else none

theorem type_injective : ∀ {a b : SrcType}, type a = type b → a = b
  | .float _, .float _, same | .bool, .bool, same => by cases same; rfl
  | .int a _, .int b _, same => by cases a <;> cases b <;> cases same <;> rfl
  | .pointer _, .pointer _, same => by rw [type_injective (Spec.Lowering.SrcType.pointer.inj same)]
  | .float _, .int _ _, same | .float _, .bool, same | .float _, .pointer _, same | .int _ _, .float _, same
  | .int _ _, .bool, same | .int _ _, .pointer _, same | .bool, .float _, same | .bool, .int _ _, same
  | .bool, .pointer _, same | .pointer _, .float _, same | .pointer _, .int _ _, same | .pointer _, .bool, same => by cases same

theorem ownType_type (own : SrcType) : ownType (type own) = some own := by
  have known : ∃ other, type other = type own := ⟨own, rfl⟩
  rw [ownType, dite_eq_left known, type_injective known.choose_spec]

noncomputable def ownValue : Spec.Lowering.SrcValue 𝕜 → Option (SrcValue 𝕜)
  | .int number => some (.int number)
  | .real number => some (.real number)
  | .pointer address target => (ownType target).map (.pointer address)
  | .str name => some (.str name)

/-- What a PTX launch gives the names of a binding. -/
noncomputable def launchOf [_root_.Field 𝕜] (params : List Frontend.Param) (launch : PtxSem.Semantics.Launch 𝕜) : Contract.Ptx.Launch 𝕜 where
  param name offset kind := do
    let param ← params.find? (·.name == name)
    ownValue (← Spec.Lowering.read launch.param (param.offset + offset) (type kind))
  descriptor name offset := do
    let param ← params.find? (·.name == name)
    let map ← launch.tmaps (param.offset + offset)
    return ⟨map.base, map.strides, map.dims⟩
  grid := extent launch.nctaid
  block := launch.ntid.map extent
  cluster := extent launch.cluster
  gridId := launch.gridid

/-- A value read at one of these types is one of these values. -/
theorem decoded {kind : SrcType} {cell : PtxSem.Semantics.Val 𝕜} {read : Spec.Lowering.SrcValue 𝕜}
    (is : (type kind).decode cell = some read) : (ownValue read).map value = some read := by
  cases kind with
  | pointer target =>
    cases cell <;> cases is
    simp [ownValue, ownType_type, value]
  | float format =>
    cases cell <;> simp only [type, Spec.Lowering.SrcType.decode, reduceCtorEq, Option.ite_none_right_eq_some] at is
    obtain ⟨_, is⟩ := is
    cases is; rfl
  | int bits signed => cases signed <;> cases cell <;> cases is <;> rfl
  | bool => cases cell <;> cases is <;> rfl

theorem value_eq [_root_.Field 𝕜] (params : List Frontend.Param) (launch : PtxSem.Semantics.Launch 𝕜)
    (binding : String → Option Var) (name : String) :
    Spec.Lowering.srcVar (fun name => (binding name).map variable_) params launch name =
      ((binding name).bind (launchOf params launch).value).map value := by
  unfold Spec.Lowering.srcVar
  beta_reduce
  cases binding name with
  | none => rfl
  | some var =>
    simp only [Option.map_some, Option.bind_some]
    cases var with
    | param param offset kind =>
      simp only [variable_, Contract.Ptx.Launch.value, launchOf, Option.bind_eq_bind]
      cases params.find? _ with
      | none => rfl
      | some found =>
        simp only [Option.bind_some]
        cases read : Spec.Lowering.read launch.param (found.offset + offset) (type kind) with
        | none => rfl
        | some result =>
          simp only [Option.bind_some]
          unfold Spec.Lowering.read at read
          split at read
          · cases read
          · obtain ⟨_, _, is⟩ := Option.bind_eq_some_iff.mp read
            exact (decoded is).symm
    | descriptor param offset part kind =>
      cases part with
      | base =>
        cases kind <;> simp only [variable_, field, type, Contract.Ptx.Launch.value, launchOf, Option.bind_eq_bind] <;>
          cases params.find? _ <;> simp only [Option.bind_none, Option.bind_some, Option.map_none] <;>
          cases launch.tmaps _ <;> rfl
      | stride k elementBytes =>
        simp only [variable_, field, Contract.Ptx.Launch.value, Contract.Ptx.Launch.count, launchOf, Option.bind_eq_bind]
        cases params.find? _ with
        | none => rfl
        | some found =>
          simp only [Option.bind_some]
          cases launch.tmaps _ with
          | none => rfl
          | some map =>
            simp only [Option.bind_some, Option.pure_def]
            cases map.strides[k]? with
            | none => rfl
            | some bytes => simp only [Option.bind_some]; split <;> rfl
      | dim k =>
        simp only [variable_, field, Contract.Ptx.Launch.value, Contract.Ptx.Launch.count, launchOf, Option.bind_eq_bind]
        cases params.find? _ with
        | none => rfl
        | some found =>
          simp only [Option.bind_some]
          cases launch.tmaps _ with
          | none => rfl
          | some map =>
            simp only [Option.bind_some, Option.pure_def]
            cases map.dims[k]? <;> rfl
    | launch var =>
      cases var with
      | grid axis => cases axis <;> rfl
      | block axis =>
        cases axis <;>
          simp only [variable_, register, PtxSem.Semantics.Launch.sreg, Contract.Ptx.Launch.value, launchOf] <;>
          cases launch.ntid <;> rfl
      | cluster axis => cases axis <;> rfl
      | gridId => rfl
    | _ => rfl

/-! ### The whole statement -/

/-- The names of a PTX binding file have their PTX values in an AMDGPU dispatch that gets the same arguments, from the file with
the variables placed one by one. -/
theorem file_values [_root_.Field 𝕜] {vars : List (String × Spec.Lowering.PtxVar)} (written : ∀ var ∈ vars, VarWritten var.2) :
    ∃ own : List (String × Var), own.map (fun var => (var.1, variable_ var.2)) = vars ∧
      ∀ (params : List Frontend.Param) (launch : PtxSem.Semantics.Launch 𝕜) (placement : Placement) (placed : List (String × SrcVar))
        (L : Dispatch), placeVars placement own = some placed →
        Contract.Passes (Contract.ptxBinding own) placement (launchOf params launch) L →
        ∀ name, Spec.Lowering.srcVar (fun name => (vars ++ Spec.Lowering.dtypeVars vars ++ Spec.Lowering.launchVars).lookup name)
            params launch name = (srcVar (𝕜 := 𝕜) (Binding.ofVars placed) L name).map value := by
  obtain ⟨own, rfl, known⟩ := vars_known written
  refine ⟨own, rfl, fun params launch placement placed L listed passes name => ?_⟩
  rw [Contract.ptx_file_expected placement own placed known listed, Contract.ptx_values_expected _ placement _ L passes name,
    ← value_eq params launch]
  congr 1
  funext name
  exact binding_eq own name

/-- The names of a PTX binding file have their PTX values in a dispatch with the layout of a binding file for AMDGPU. The entries of
that file stand for the variables of the PTX one. The dispatch is the given one but for the bytes of the arguments with fields of
descriptors, and the launch has what the entries ask for. -/
theorem file_launch [_root_.Field 𝕜] {vars : List (String × Spec.Lowering.PtxVar)} (written : ∀ var ∈ vars, VarWritten var.2) :
    ∃ own : List (String × Var), own.map (fun var => (var.1, variable_ var.2)) = vars ∧
      ∀ (params : List Frontend.Param) (launch : PtxSem.Semantics.Launch 𝕜) (target : Target) (args : List AMDGPU.Launch.Arg)
        (json : Lean.Json) (kernel : Option String) (entry : Lean.Json) (entries : Std.TreeMap.Raw String Lean.Json) (binding : Binding)
        (start : Dispatch),
        Contract.EntryOf json kernel entry → entry.getObjVal? "vars" = .ok (.obj entries) →
        Binding.ofJson target args json kernel = .ok binding →
        List.Forall₂ (fun source var => var.1 = source.1 ∧ Contract.StandsFor target source.2 var.2) entries.toList own →
        Contract.Asked target entries.toList own (launchOf params launch) start →
        ∃ kernarg : Memory, let L := { start with kernarg := kernarg }
          (∀ abi, start.Legal abi → (∀ hidden ∈ abi.hidden, ∀ arg ∈ args,
              hidden.2 + (match hidden.1 with | .blockCount _ => 4 | _ => 2) ≤ arg.offset ∨ arg.offset + arg.size ≤ hidden.2) →
            L.Legal abi) ∧
          ∀ name, (∀ axis, Contract.ptxBinding own name = some (.launch (.block axis)) → launch.ntid ≠ none) →
            (∀ axis, Contract.ptxBinding own name = some (.launch (.cluster axis)) →
              Contract.ClusterOf entry [("clusterDim.x", .compileTime launch.cluster.x), ("clusterDim.y", .compileTime launch.cluster.y),
                ("clusterDim.z", .compileTime launch.cluster.z)]) →
            Spec.Lowering.srcVar (fun name => (vars ++ Spec.Lowering.dtypeVars vars ++ Spec.Lowering.launchVars).lookup name)
              params launch name = (srcVar (𝕜 := 𝕜) binding L name).map value := by
  obtain ⟨own, rfl, known⟩ := vars_known written
  refine ⟨own, rfl, fun params launch target args json kernel entry entries binding start given object reads stands asked => ?_⟩
  obtain ⟨kernarg, _, legal, values⟩ := Contract.ptx_launch_expected target args json kernel entry entries binding own
    (launchOf params launch) start given object reads stands known asked
  refine ⟨kernarg, legal, fun name blocks clusters => ?_⟩
  have blocks_ : ∀ axis, Contract.ptxBinding own name = some (.launch (.block axis)) → (launchOf params launch).block ≠ none :=
    fun axis is none_ => blocks axis is (Option.map_eq_none_iff.mp none_)
  rw [values name blocks_ clusters, ← value_eq params launch]
  congr 1
  funext name
  exact binding_eq own name

/-! ### Plain arguments by their names -/

/-- The cell of a PTX parameter block that the host fills with the code `code`. A float has its number, and a NaN stays the code. -/
def HoldsCode [RatCast 𝕜] (kind : SrcType) (code : ℕ) (cell : PtxSem.Semantics.Val 𝕜) : Prop :=
  match kind with
  | .float format => match floatValue format code with
    | some number => cell = .num format number.cast
    | none => cell = .int code
  | _ => cell = .int code

/-- The PTX parameter block has the bytes `block` in the variables of the file, and each parameter that they name exists. -/
def HoldsBytes [_root_.Field 𝕜] (params : List Frontend.Param) (launch : PtxSem.Semantics.Launch 𝕜) (block : Memory)
    (vars : List (String × Var)) : Prop :=
  ∀ var ∈ vars, ∀ name place kind, var.2 = .param name place kind → ∃ param bits cell,
    params.find? (·.name == name) = some param ∧ kind.width? = some bits ∧
    PtxSem.Semantics.MemRead.load launch.param (param.offset + place) (width bits) = some cell ∧
    HoldsCode kind (loadNat block (param.offset + place) bits.bytes) cell

theorem width_type {kind : SrcType} (known : Contract.PtxWritten kind) {bits : Width} (is : kind.width? = some bits) :
    (type kind).ptxWidth = some (width bits) := by
  cases kind with
  | float format =>
    cases known with
    | float known =>
      simp only [Contract.ptxFormats, List.mem_cons, List.not_mem_nil, or_false] at known
      rcases known with rfl | rfl | rfl | rfl | rfl | rfl <;> cases is <;> rfl
  | int => cases is; rfl
  | bool => cases is; rfl
  | pointer => cases is; rfl

/-- A variable has the value of its bytes. -/
theorem param_value [_root_.Field 𝕜] {params : List Frontend.Param} {launch : PtxSem.Semantics.Launch 𝕜} {block : Memory} {name : String}
    {place : ℕ} {kind : SrcType} (known : Contract.PtxWritten kind) {param : Frontend.Param} {bits : Width}
    {cell : PtxSem.Semantics.Val 𝕜} (found : params.find? (·.name == name) = some param) (wide : kind.width? = some bits)
    (loads : PtxSem.Semantics.MemRead.load launch.param (param.offset + place) (width bits) = some cell)
    (holds : HoldsCode kind (loadNat block (param.offset + place) bits.bytes) cell) :
    (launchOf params launch).param name place kind = MemRead.load block (param.offset + place) kind := by
  have positive : ¬((param.offset : ℤ) + (place : ℤ) < 0) := by omega
  have address : ((param.offset : ℤ) + (place : ℤ)).toNat = param.offset + place := by omega
  simp only [launchOf, found, Option.bind_eq_bind, Option.bind_some, Spec.Lowering.read, positive, ite_false, address,
    width_type known wide, loads, MemRead.load, wide]
  generalize loadNat block (param.offset + place) bits.bytes = code at holds
  cases kind with
  | float format =>
    simp only [HoldsCode] at holds
    cases number : floatValue format code with
    | none => rw [number] at holds; subst holds; simp [type, Spec.Lowering.SrcType.decode, SrcType.decode, number]
    | some number_ => rw [number] at holds; subst holds; simp [type, Spec.Lowering.SrcType.decode, SrcType.decode, number, ownValue]
  | int bits signed =>
    cases wide
    subst holds
    cases signed with
    | false => rfl
    | true =>
      cases bits <;> simp only [type, width, Spec.Lowering.SrcType.decode, SrcType.decode, Option.bind_some, ownValue] <;>
        simp only [PtxSem.Semantics.Width.bits, Width.bits] <;> norm_cast
  | bool => subst holds; rfl
  | pointer target =>
    subst holds
    simp [type, Spec.Lowering.SrcType.decode, SrcType.decode, ownValue, ownType_type]

/-- `file_launch` with the plain arguments paired by name: each entry of the file for AMDGPU stands for the variable with its name, and
the dispatch gets the bytes of that variable's parameter. Where two plain arguments share a byte, their parameters have to agree
there, since one byte of the segment cannot have two values. -/
theorem file_arguments [_root_.Field 𝕜] {vars : List (String × Spec.Lowering.PtxVar)} (written : ∀ var ∈ vars, VarWritten var.2) :
    ∃ own : List (String × Var), own.map (fun var => (var.1, variable_ var.2)) = vars ∧
      ∀ (params : List Frontend.Param) (launch : PtxSem.Semantics.Launch 𝕜) (target : Target) (args : List AMDGPU.Launch.Arg)
        (json : Lean.Json) (kernel : Option String) (entry : Lean.Json) (entries : Std.TreeMap.Raw String Lean.Json) (binding : Binding)
        (start : Dispatch) (block : Memory),
        Contract.EntryOf json kernel entry → entry.getObjVal? "vars" = .ok (.obj entries) →
        Binding.ofJson target args json kernel = .ok binding →
        List.Forall₂ (fun source var => var.1 = source.1 ∧ Contract.StandsFor target source.2 var.2) entries.toList own →
        Contract.SameLaunch target entries.toList (launchOf params launch) start → HoldsBytes params launch block own →
        (∀ one ∈ entries.toList.zip own, ∀ other ∈ entries.toList.zip own, ∀ address a b,
          let first (name : String) := (params.find? (·.name == name)).map Frontend.Param.offset
          Contract.Takes target first one address a → Contract.Takes target first other address b → block a = block b) →
        ∃ kernarg : Memory, let L := { start with kernarg := kernarg }
          (∀ abi, start.Legal abi → (∀ hidden ∈ abi.hidden, ∀ arg ∈ args,
              hidden.2 + (match hidden.1 with | .blockCount _ => 4 | _ => 2) ≤ arg.offset ∨ arg.offset + arg.size ≤ hidden.2) →
            L.Legal abi) ∧
          ∀ name, (∀ axis, Contract.ptxBinding own name = some (.launch (.block axis)) → launch.ntid ≠ none) →
            (∀ axis, Contract.ptxBinding own name = some (.launch (.cluster axis)) →
              Contract.ClusterOf entry [("clusterDim.x", .compileTime launch.cluster.x), ("clusterDim.y", .compileTime launch.cluster.y),
                ("clusterDim.z", .compileTime launch.cluster.z)]) →
            Spec.Lowering.srcVar (fun name => (vars ++ Spec.Lowering.dtypeVars vars ++ Spec.Lowering.launchVars).lookup name)
              params launch name = (srcVar (𝕜 := 𝕜) binding L name).map value := by
  obtain ⟨own, rfl, known⟩ := vars_known written
  refine ⟨own, rfl, fun params launch target args json kernel entry entries binding start block given object reads stands same holds agree => ?_⟩
  obtain ⟨kernarg, _, legal, values⟩ := Contract.ptx_arguments_expected target args json kernel entry entries binding own
    (launchOf params launch) start block (fun name => (params.find? (·.name == name)).map Frontend.Param.offset) given object reads stands
    known same
    { value := fun var member name place kind is => by
        obtain ⟨param, bits, cell, found, wide, loads, holds⟩ := holds var member name place kind is
        exact ⟨param.offset, by rw [found]; rfl,
          param_value (known var member kind (by rw [is]; rfl)) found wide loads holds⟩
      agree := agree }
  refine ⟨kernarg, legal, fun name blocks clusters => ?_⟩
  have blocks_ : ∀ axis, Contract.ptxBinding own name = some (.launch (.block axis)) → (launchOf params launch).block ≠ none :=
    fun axis is none_ => blocks axis is (Option.map_eq_none_iff.mp none_)
  rw [values name blocks_ clusters, ← value_eq params launch]
  congr 1
  funext name
  exact binding_eq own name

end AMDGPU.Lowering.Ptx

#print axioms AMDGPU.Lowering.Ptx.file_arguments
#print axioms AMDGPU.Lowering.Contract.ptx_arguments_expected
#print axioms AMDGPU.Lowering.Contract.plain_bytes_expected
#print axioms AMDGPU.Lowering.Ptx.file_values
#print axioms AMDGPU.Lowering.Ptx.file_launch
#print axioms AMDGPU.Lowering.Ptx.width_read
#print axioms AMDGPU.Lowering.Ptx.format_read
#print axioms AMDGPU.Lowering.Contract.ptx_values_expected
#print axioms AMDGPU.Lowering.Contract.ptx_passed_expected
#print axioms AMDGPU.Lowering.Contract.ptx_file_expected
#print axioms AMDGPU.Lowering.Contract.ptx_read_expected
#print axioms AMDGPU.Lowering.Contract.ptx_launch_expected
#print axioms AMDGPU.Lowering.Contract.holds_expected
#print axioms AMDGPU.Lowering.Contract.ptx_field_written_expected
#print axioms AMDGPU.Lowering.Contract.tensor_map_file_expected
#print axioms AMDGPU.Lowering.Contract.binding_file_exact
