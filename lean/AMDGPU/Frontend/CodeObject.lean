import Lean

/-!
A captured file as a value the kernel can compute with. `code_object% "kernel.hsaco"` reads the file
next to the Lean source and yields its size and its bytes as one little-endian number, so a theorem
that mentions the value is a theorem about those bytes. Reading a field is a shift and a remainder,
which the kernel does with GMP arithmetic.
-/

namespace AMDGPU.Frontend

/-- A file. Byte `k` is bits `8 * k` to `8 * k + 7` of `bits`. -/
structure File where
  size : Nat
  bits : Nat
  deriving DecidableEq

/-- A diagnostic, with the offset in the file or in the code at which the problem is. -/
abbrev Result := Except String

def require (condition : Bool) (message : String) : Result Unit :=
  if condition then .ok () else .error message

def errorOf {α : Type} : Result α → Option String
  | .ok _ => none
  | .error message => some message

/-- A successful step of a check, and what follows it. -/
theorem Result.bind_ok {α β : Type} {first : Result α} {next : α → Result β} {value : β}
    (h : first >>= next = .ok value) : ∃ middle, first = .ok middle ∧ next middle = .ok value := by
  cases first with
  | error => cases h
  | ok middle => exact ⟨middle, rfl, h⟩

theorem require_ok {condition : Bool} {message : String} (h : require condition message = .ok ()) :
    condition = true := by
  unfold require at h
  split at h
  · assumption
  · cases h

theorem forM_require {α : Type} {list : List α} {condition : α → Bool} {message : α → String}
    (h : (list.forM fun a => require (condition a) (message a)) = .ok ()) :
    ∀ a ∈ list, condition a = true := by
  induction list with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨_, own, later⟩ := Result.bind_ok h
    intro a member
    rcases List.mem_cons.1 member with rfl | member
    · exact require_ok own
    · exact ih later a member

namespace File

/-- The bytes from a multiple of 256 on, with room for `count` bytes behind any of the first 256. -/
def chunk (file : File) (index count : Nat) : Nat :=
  file.bits >>> (2048 * index) % 2 ^ (2048 + 8 * count)

/-- The little-endian number in `count` bytes from `offset`. Bytes past the end read as zero. The kernel keeps
every number that it computes, so the shift of the whole file is one that the fields of 256 bytes share. -/
def field (file : File) (offset count : Nat) : Nat :=
  file.chunk (offset / 256) count >>> (8 * (offset % 256)) % 2 ^ (8 * count)

theorem field_eq (file : File) (offset count : Nat) :
    file.field offset count = file.bits >>> (8 * offset) % 2 ^ (8 * count) := by
  apply Nat.eq_of_testBit_eq
  intro bit
  simp only [field, chunk, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases inside : bit < 8 * count
  · have : 8 * (offset % 256) + bit < 2048 + 8 * count := by omega
    simp only [inside, this, decide_true, Bool.true_and]
    congr 1
    omega
  · simp [inside]

/-- `field`, for bytes that must be inside the file. -/
def read (file : File) (offset count : Nat) : Result Nat :=
  if offset + count ≤ file.size then .ok (file.field offset count)
  else .error s!"byte {offset}: {count} bytes read past the end of the file ({file.size} bytes)"

/-- Bytes `offset` to `offset + count - 1` as a file of their own. -/
def slice (file : File) (offset count : Nat) : Result File :=
  return { size := count, bits := ← file.read offset count }

/-- The file with the bytes from `offset` replaced by the `count` bytes of `value`. -/
def patch (file : File) (offset count value : Nat) : File :=
  { file with
    bits := file.field 0 offset + 2 ^ (8 * offset) * (value % 2 ^ (8 * count) +
      2 ^ (8 * count) * (file.bits >>> (8 * (offset + count)))) }

/-- The first `size` bytes. -/
def truncate (file : File) (size : Nat) : File := ⟨size, file.field 0 size⟩

/-- `2 ^ levels` numbers of `width` bits from the low end of `bits`, put before `rest`. Halving keeps
the numbers short, so the cost is `n log n` instead of quadratic. -/
def pieces (width : Nat) : (levels bits : Nat) → List Nat → List Nat
  | 0, bits, rest => bits % 2 ^ width :: rest
  | levels + 1, bits, rest =>
    let half := width * 2 ^ levels
    pieces width levels (bits % 2 ^ half) (pieces width levels (bits >>> half) rest)

/-- All bytes, in order. -/
def bytes (file : File) : List Nat :=
  (pieces 8 (Nat.log2 file.size + 1) file.bits []).take file.size

/-- All 32-bit words, in order. A last incomplete word is left out. -/
def words (file : File) : List Nat :=
  (pieces 32 (Nat.log2 file.size) file.bits []).take (file.size / 4)

end File

/-- The bytes of a name. -/
def nameBytes (name : String) : List Nat := name.toList.map Char.toNat

section
open Lean Elab Term Meta

/-- The number whose little-endian bytes are `data[start:stop]`. -/
private partial def littleEndian (data : ByteArray) (start stop : Nat) : Nat :=
  if stop ≤ start then 0
  else if stop = start + 1 then (data.get! start).toNat
  else
    let middle := (start + stop) / 2
    littleEndian data start middle + littleEndian data middle stop <<< (8 * (middle - start))

/-- Read a file, its path relative to the Lean source being elaborated. -/
def readCodeObject (path : String) : TermElabM File := do
  let source := System.FilePath.mk (← getFileName)
  let file := (source.parent.getD ".") / path
  let data ← try IO.FS.readBinFile file catch _ => throwError "cannot read {file}"
  return { size := data.size, bits := littleEndian data 0 data.size }

/-- `code_object% "path"`: the bytes of a file, its path relative to this Lean source. -/
elab "code_object% " path:str : term => do
  let file ← readCodeObject path.getString
  return mkApp2 (mkConst ``File.mk) (mkRawNatLit file.size) (mkRawNatLit file.bits)

end

end AMDGPU.Frontend
