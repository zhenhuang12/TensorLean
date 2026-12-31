import AMDGPU.Frontend.Elf
import AMDGPU.Frontend.Launch
import AMDGPU.Frontend.MessagePack

/-!
The `NT_AMDGPU_METADATA` note of a code object V5 (LLVM AMDGPU usage, "Code Object V3 Metadata" to
"Code Object V5 Metadata"): the target and, for each kernel, its arguments and resources. Keys that
the documentation does not define are rejected with their offset.
-/

namespace AMDGPU.Frontend

/-- One argument of a kernel: a range of its kernarg segment. -/
structure Param where
  /-- `.name`, which Triton leaves out -/
  name : Option String
  offset : Nat
  size : Nat
  /-- `.value_kind`: `by_value`, `global_buffer`, `hidden_block_count_x`, … -/
  kind : String
  addressSpace : Option String
  deriving DecidableEq, Repr

structure Metadata where
  name : String
  /-- the descriptor's symbol -/
  symbol : String
  params : List Param
  kernargBytes : Nat
  kernargAlign : Nat
  groupBytes : Nat
  privateBytes : Nat
  waveSize : Nat
  sgprs : Nat
  vgprs : Nat
  agprs : Nat
  maxWorkgroup : Nat
  /-- `.reqd_workgroup_size`, when the kernel fixes the workgroup's shape -/
  workgroup : Option (Nat × Nat × Nat)
  dynamicStack : Bool
  /-- `.uniform_work_group_size`: every workgroup is whole -/
  uniform : Bool
  deriving DecidableEq, Repr

namespace Metadata

abbrev Entries := List (String × Nat × Value)

def lookup (entries : Entries) (key : String) : Option (Nat × Value) :=
  (entries.find? (·.1 == key)).map (·.2)

/-- A field that must be present. `at_` is the offset of the map, for the diagnostic. -/
def field {α : Type} (entries : Entries) (at_ : Nat) (key type : String) (get : Value → Option α) :
    Result α :=
  match lookup entries key with
  | none => .error s!"byte {at_}: metadata without {key}"
  | some (offset, value) => match get value with
    | some result => .ok result
    | none => .error s!"byte {offset}: {key} is not {type}"

def optional {α : Type} (entries : Entries) (key type : String) (get : Value → Option α) :
    Result (Option α) :=
  match lookup entries key with
  | none => .ok none
  | some (offset, value) => match get value with
    | some result => .ok (some result)
    | none => .error s!"byte {offset}: {key} is not {type}"

def nat? : Value → Option Nat
  | .int (.ofNat value) => some value
  | _ => none

def text? : Value → Option String
  | .text value => some value
  | _ => none

def bool? : Value → Option Bool
  | .bool value => some value
  | _ => none

def array? : Value → Option (List Value)
  | .array items => some items
  | _ => none

def map? : Value → Option Entries
  | .map entries => some entries
  | _ => none

def triple? : Value → Option (Nat × Nat × Nat)
  | .array [x, y, z] => return (← nat? x, ← nat? y, ← nat? z)
  | _ => none

/-- Every key is one of `known`. -/
def requireKnown (entries : Entries) (known : List String) : Result Unit :=
  entries.forM fun (key, offset, _) =>
    require (known.contains key) s!"byte {offset}: unknown metadata key {key}"

def paramKeys : List String :=
  [".name", ".type_name", ".size", ".offset", ".value_kind", ".value_type", ".pointee_align",
    ".address_space", ".access", ".actual_access", ".is_const", ".is_restrict", ".is_volatile",
    ".is_pipe"]

def kernelKeys : List String :=
  [".name", ".symbol", ".language", ".language_version", ".args", ".reqd_workgroup_size",
    ".workgroup_size_hint", ".vec_type_hint", ".kernarg_segment_size", ".group_segment_fixed_size",
    ".private_segment_fixed_size", ".kernarg_segment_align", ".wavefront_size", ".sgpr_count",
    ".vgpr_count", ".agpr_count", ".max_flat_workgroup_size", ".sgpr_spill_count",
    ".vgpr_spill_count", ".kind", ".uses_dynamic_stack", ".uniform_work_group_size"]

/-- Argument kinds with the size of the value the host or the runtime writes, if it is fixed. Images,
samplers, pipes and queues have no meaning on these targets and are not listed. -/
def valueKinds : List (String × Option Nat) :=
  [("by_value", none), ("global_buffer", some 8), ("dynamic_shared_pointer", some 4),
    ("hidden_block_count_x", some 4), ("hidden_block_count_y", some 4),
    ("hidden_block_count_z", some 4), ("hidden_group_size_x", some 2),
    ("hidden_group_size_y", some 2), ("hidden_group_size_z", some 2), ("hidden_remainder_x", some 2),
    ("hidden_remainder_y", some 2), ("hidden_remainder_z", some 2),
    ("hidden_global_offset_x", some 8), ("hidden_global_offset_y", some 8),
    ("hidden_global_offset_z", some 8), ("hidden_grid_dims", some 2), ("hidden_none", none),
    ("hidden_printf_buffer", some 8), ("hidden_hostcall_buffer", some 8),
    ("hidden_multigrid_sync_arg", some 8), ("hidden_heap_v1", some 8),
    ("hidden_default_queue", some 8), ("hidden_completion_action", some 8),
    ("hidden_dynamic_lds_size", some 4), ("hidden_private_base", some 4),
    ("hidden_shared_base", some 4), ("hidden_queue_ptr", some 8)]

def param (at_ : Nat) (value : Value) : Result Param := do
  let some entries := map? value | .error s!"byte {at_}: a kernel argument is not a map"
  requireKnown entries paramKeys
  let at_ := (entries.head?.map (·.2.1)).getD at_
  let kind ← field entries at_ ".value_kind" "a string" text?
  let size ← field entries at_ ".size" "a natural number" nat?
  match valueKinds.lookup kind with
  | none => .error s!"byte {at_}: unknown argument kind {kind}"
  | some fixed => require (fixed.all (· == size)) s!"byte {at_}: {kind} of {size} bytes"
  return { name := ← optional entries ".name" "a string" text?
           offset := ← field entries at_ ".offset" "a natural number" nat?
           size, kind, addressSpace := ← optional entries ".address_space" "a string" text? }

def kernel (at_ : Nat) (value : Value) : Result Metadata := do
  let some entries := map? value | .error s!"byte {at_}: a kernel is not a map"
  requireKnown entries kernelKeys
  let at_ := (entries.head?.map (·.2.1)).getD at_
  let nat (key : String) : Result Nat := field entries at_ key "a natural number" nat?
  let args := (← optional entries ".args" "an array" array?).getD []
  let argsAt := ((lookup entries ".args").map (·.1)).getD at_
  let params ← args.mapM (param argsAt)
  let kernargBytes ← nat ".kernarg_segment_size"
  require (Launch.checkArgs kernargBytes 0 (params.map fun p => ⟨p.offset, p.size⟩))
    s!"byte {argsAt}: arguments overlap, are empty or leave the kernarg segment"
  let kind := (← optional entries ".kind" "a string" text?).getD "normal"
  require (kind == "normal") s!"byte {at_}: kernel of kind {kind}"
  let kernargAlign ← nat ".kernarg_segment_align"
  require (0 < kernargAlign && 2 ^ kernargAlign.log2 == kernargAlign)
    s!"byte {at_}: kernarg alignment {kernargAlign}"
  let maxWorkgroup ← nat ".max_flat_workgroup_size"
  require (0 < maxWorkgroup) s!"byte {at_}: empty workgroups"
  let workgroup ← optional entries ".reqd_workgroup_size" "three natural numbers" triple?
  let workgroup := if workgroup == some (0, 0, 0) then none else workgroup
  require (workgroup.all fun (x, y, z) => 0 < x * y * z && x * y * z ≤ maxWorkgroup)
    s!"byte {at_}: the required workgroup size is not within .max_flat_workgroup_size"
  return { name := ← field entries at_ ".name" "a string" text?
           symbol := ← field entries at_ ".symbol" "a string" text?
           params, kernargBytes, kernargAlign, groupBytes := ← nat ".group_segment_fixed_size"
           privateBytes := ← nat ".private_segment_fixed_size", waveSize := ← nat ".wavefront_size"
           sgprs := ← nat ".sgpr_count", vgprs := ← nat ".vgpr_count", agprs := ← nat ".agpr_count"
           maxWorkgroup, workgroup
           dynamicStack := (← optional entries ".uses_dynamic_stack" "a boolean" bool?).getD false
           uniform := (← optional entries ".uniform_work_group_size" "a natural number" nat?) == some 1 }

end Metadata

namespace File

/-- `NT_AMDGPU_METADATA`, the vendor name `AMDGPU` with its padding, and its length. -/
def metadataNote : Nat × Nat × Nat := (32, 7, 0x555047444d41)

/-- Offset and size of the metadata in the note section between `offset` and `stop`. Notes of other
vendors are passed over. -/
def note (file : File) (stop : Nat) : (fuel offset : Nat) → Result (List (Nat × Nat))
  | 0, offset => .error s!"byte {offset}: note without an end"
  | fuel + 1, offset =>
    if offset = stop then .ok [] else do
      let nameSize ← file.read offset 4
      let size ← file.read (offset + 4) 4
      let kind ← file.read (offset + 8) 4
      let name ← file.read (offset + 12) nameSize
      let start := offset + 12 + (nameSize + 3) / 4 * 4
      let next := start + (size + 3) / 4 * 4
      require (next ≤ stop) s!"byte {offset}: note past the end of its section"
      let rest ← file.note stop fuel next
      return if (kind, nameSize, name) == metadataNote then (start, size) :: rest else rest

/-- The metadata of every kernel, checked against the target in `e_flags`. -/
def metadata (file : File) (sections : List Section) (id : TargetId) : Result (List Metadata) := do
  let owner ← section_ sections ".note"
  match ← file.note (owner.offset + owner.size) owner.size owner.offset with
  | [(start, size)] =>
    let (value, stop) ← file.value size start
    require (stop == start + size) s!"byte {stop}: metadata ends before its note"
    let some entries := Metadata.map? value | .error s!"byte {start}: metadata is not a map"
    Metadata.requireKnown entries ["amdhsa.version", "amdhsa.target", "amdhsa.kernels"]
    let version ← Metadata.field entries start "amdhsa.version" "two natural numbers" fun
      | .array [major, minor] => return (← Metadata.nat? major, ← Metadata.nat? minor)
      | _ => none
    require (version == (1, 2)) s!"byte {start}: metadata version {version.1}.{version.2}"
    let target ← Metadata.field entries start "amdhsa.target" "a string" Metadata.text?
    require (target == id.name) s!"byte {start}: amdhsa.target is {target}, e_flags say {id.name}"
    (← Metadata.field entries start "amdhsa.kernels" "an array" Metadata.array?).mapM
      (Metadata.kernel start)
  | [] => .error s!"byte {owner.offset}: no NT_AMDGPU_METADATA note"
  | _ => .error s!"byte {owner.offset}: several NT_AMDGPU_METADATA notes"

end File

end AMDGPU.Frontend
