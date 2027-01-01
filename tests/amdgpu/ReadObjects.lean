import AMDGPU.Frontend.Load

/-!
Run the reader on every kernel of the given code objects.

  cd lean && lake env lean --run ../tests/amdgpu/ReadObjects.lean kernel.hsaco ...

Each line has the file, the kernel, the `MODE` of its descriptor and the outcome: `loaded`, or the step that
rejects the kernel with its message. `file` reads bytes, symbols, descriptor and metadata, `code` decodes and
checks the instructions, `structure` finds the structured program. The kernels of a file run in parallel.
-/

open AMDGPU AMDGPU.Frontend

partial def littleEndian (data : ByteArray) (start stop : Nat) : Nat :=
  if stop ≤ start then 0
  else if stop = start + 1 then (data.get! start).toNat
  else
    let middle := (start + stop) / 2
    littleEndian data start middle + littleEndian data middle stop <<< (8 * (middle - start))

/-- `kernel` is `file.kernel name`. -/
def outcome (kernel : Result Kernel) : String :=
  match kernel with
  | .error message => s!"-\tfile\t{message}"
  | .ok kernel =>
    let mode := "0x" ++ String.ofList (Nat.toDigits 16 kernel.descriptor.mode)
    match kernel.checkedCode with
    | .error message => s!"{mode}\tcode\t{message}"
    | .ok _ => match kernel.load with
      | .error message => s!"{mode}\tstructure\t{message}"
      | .ok _ => s!"{mode}\tloaded\t{kernel.words.length} words"

def main (paths : List String) : IO Unit := do
  for path in paths do
    let data ← IO.FS.readBinFile path
    let file : File := { size := data.size, bits := littleEndian data 0 data.size }
    match (return (← file.target, ← file.container) : Result _) with
    | .error message => IO.println s!"{path}\t-\t-\tfile\t{message}"
    | .ok (id, container) =>
      -- `File.kernel`, with the parts that all kernels share read once
      let metadata := file.metadata container.sections id
      let names := (container.symbols.filter (·.kind == 2)).map (·.name)
      let tasks := names.map fun name => (name, Task.spawn fun _ =>
        outcome (file.kernelIn id container metadata name))
      for (name, task) in tasks do
        IO.println s!"{path}\t{name}\t{task.get}"
