import AMDGPU.Frontend.Elf
import AMDGPU.Frontend.Launch
import AMDGPU.Frontend.MessagePack

/-!
The `NT_AMDGPU_METADATA` note of a code object (LLVM AMDGPU usage, "Code Object V3 Metadata" to
"Code Object V6 Metadata"): the target and, for each kernel, its arguments and resources. Unknown
keys are rejected with their offset. AITER's hand-written assembly has metadata of version 1.0, which
names no target.
-/

namespace AMDGPU.Frontend

/-- One argument of a kernel: a range of its kernarg segment. -/
structure Param where
  /-- `.name`, which Triton leaves out. AITER's assembly gives one name to several arguments. -/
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
  /-- `.agpr_count`, which assembly may leave out -/
  agprs : Option Nat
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

/-- HIP's compiler writes `.gfx1250_revision` into the kernels of every target. LLVM's documentation
does not have it, and nothing here depends on it. -/
def kernelKeys : List String :=
  [".name", ".symbol", ".language", ".language_version", ".args", ".reqd_workgroup_size",
    ".workgroup_size_hint", ".vec_type_hint", ".kernarg_segment_size", ".group_segment_fixed_size",
    ".private_segment_fixed_size", ".kernarg_segment_align", ".wavefront_size", ".sgpr_count",
    ".vgpr_count", ".agpr_count", ".max_flat_workgroup_size", ".sgpr_spill_count",
    ".vgpr_spill_count", ".kind", ".uses_dynamic_stack", ".uniform_work_group_size",
    ".gfx1250_revision"]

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

/-- The address space that an argument of a kind has. Only pointers have one. -/
def addressSpaceOf (kind : String) : Option String :=
  if kind == "global_buffer" then some "global"
  else if kind == "dynamic_shared_pointer" then some "local" else none

/-- What `.access` and `.actual_access` may say. -/
def accesses : List String := ["read_only", "write_only", "read_write"]

/-- The byte of a key, or that of the map if it is missing. -/
def placeOf (entries : Entries) (at_ : Nat) (key : String) : Nat :=
  ((lookup entries key).map (·.1)).getD at_

def requireAccess (entries : Entries) (at_ : Nat) (key : String) : Result Unit := do
  let access ← optional entries key "a string" text?
  require (access.all accesses.contains)
    s!"byte {placeOf entries at_ key}: {key} {access.getD ""} of an argument"

def param (at_ : Nat) (value : Value) : Result Param := do
  let some entries := map? value | .error s!"byte {at_}: a kernel argument is not a map"
  requireKnown entries paramKeys
  let at_ := (entries.head?.map (·.2.1)).getD at_
  let kind ← field entries at_ ".value_kind" "a string" text?
  let size ← field entries at_ ".size" "a natural number" nat?
  match valueKinds.lookup kind with
  | none => .error s!"byte {at_}: unknown argument kind {kind}"
  | some fixed => require (fixed.all (· == size)) s!"byte {at_}: {kind} of {size} bytes"
  let addressSpace ← optional entries ".address_space" "a string" text?
  require (addressSpace == addressSpaceOf kind)
    s!"byte {placeOf entries at_ ".address_space"}: {kind} in address space {addressSpace.getD "none"}"
  requireAccess entries at_ ".access"
  requireAccess entries at_ ".actual_access"
  let name ← optional entries ".name" "a string" text?
  require (name != some "") s!"byte {placeOf entries at_ ".name"}: empty argument name"
  return { name, offset := ← field entries at_ ".offset" "a natural number" nat?
           size, kind, addressSpace }

/-- The metadata of one kernel. `.symbol` is `.name` with `.kd` after it. -/
def kernel (at_ : Nat) (value : Value) : Result Metadata := do
  let some entries := map? value | .error s!"byte {at_}: a kernel is not a map"
  requireKnown entries kernelKeys
  let at_ := (entries.head?.map (·.2.1)).getD at_
  let nat (key : String) : Result Nat := field entries at_ key "a natural number" nat?
  let args := (← optional entries ".args" "an array" array?).getD []
  let argsAt := placeOf entries at_ ".args"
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
  let name ← field entries at_ ".name" "a string" text?
  let symbol ← field entries at_ ".symbol" "a string" text?
  require (symbol == name ++ ".kd")
    s!"byte {placeOf entries at_ ".symbol"}: kernel {name} with the descriptor {symbol}"
  return { name, symbol, params, kernargBytes, kernargAlign, groupBytes := ← nat ".group_segment_fixed_size"
           privateBytes := ← nat ".private_segment_fixed_size", waveSize := ← nat ".wavefront_size"
           sgprs := ← nat ".sgpr_count", vgprs := ← nat ".vgpr_count", agprs := ← optional entries ".agpr_count" "a natural number" nat?
           maxWorkgroup, workgroup
           dynamicStack := (← optional entries ".uses_dynamic_stack" "a boolean" bool?).getD false
           uniform := (← optional entries ".uniform_work_group_size" "a natural number" nat?) == some 1 }

end Metadata

namespace File

/-- Offset and size of the metadata. The note section is one note of type `NT_AMDGPU_METADATA`: the size 7
of the vendor's name, the size of the metadata, the type 32, and `AMDGPU` with two zero bytes. -/
def note (file : File) (owner : Section) : Result (Nat × Nat) := do
  file.expect owner.offset 4 7 "size of the vendor's name in the note"
  let size ← file.read (owner.offset + 4) 4
  file.expect (owner.offset + 8) 4 32 "type of the note"
  file.expect (owner.offset + 12) 8 0x555047444d41 "vendor of the note"
  require (owner.size == 20 + (size + 3) / 4 * 4)
    s!"byte {owner.offset + 4}: a note of {size} bytes does not fill its section"
  return (owner.offset + 20, size)

/-- The metadata of every kernel, checked against the target in `e_flags`. -/
def metadata (file : File) (sections : List Section) (id : TargetId) : Result (List Metadata) := do
  let owner ← section_ sections ".note"
  let (start, size) ← file.note owner
  let (value, stop) ← file.value size start
  require (stop == start + size) s!"byte {stop}: metadata ends before its note"
  let some entries := Metadata.map? value | .error s!"byte {start}: metadata is not a map"
  Metadata.requireKnown entries ["amdhsa.version", "amdhsa.target", "amdhsa.kernels"]
  let version ← Metadata.field entries start "amdhsa.version" "two natural numbers" fun
    | .array [major, minor] => return (← Metadata.nat? major, ← Metadata.nat? minor)
    | _ => none
  require (version == (1, 2) || version == (1, 0))
    s!"byte {start}: metadata version {version.1}.{version.2}"
  let target ← Metadata.optional entries "amdhsa.target" "a string" Metadata.text?
  if version == (1, 0) then
    require target.isNone s!"byte {start}: metadata version 1.0 with amdhsa.target"
  else
    require (target == some id.name || target == some id.subarchName)
      s!"byte {start}: amdhsa.target is {target.getD "missing"}, e_flags say {id.name}"
  (← Metadata.field entries start "amdhsa.kernels" "an array" Metadata.array?).mapM
    (Metadata.kernel start)

end File

end AMDGPU.Frontend
