import Lean

/-!
Terms that record what a module declares, evaluated while a statement is compiled. They let a
statement speak about attributes, opaque constants and imports, which have no value of their own.
-/

namespace AMDGPU.Shared

open Lean Elab Term Meta

private def moduleIndex (moduleName : Name) : TermElabM Nat := do
  let some index := (← getEnv).getModuleIdx? moduleName
    | throwError "module {moduleName} is not imported"
  return index

/-- `opaque_constants% M`: the opaque constants module `M` declares, with their types, by name. -/
elab "opaque_constants% " moduleName:ident : term => do
  let index ← moduleIndex moduleName.getId
  let environment ← getEnv
  let mut found : Array (String × String) := #[]
  for name in environment.header.moduleData[index]!.constNames do
    if let some (.opaqueInfo info) := environment.find? name then
      if !name.isInternal then
        found := found.push (name.toString, toString (← ppExpr info.type))
  return toExpr (found.qsort fun a b => a.1 < b.1).toList

/-- `module_imports% M`: the modules `M` imports directly, by name, without the prelude. -/
elab "module_imports% " moduleName:ident : term => do
  let index ← moduleIndex moduleName.getId
  let imports := (← getEnv).header.moduleData[index]!.imports.map (·.module.toString)
  return toExpr ((imports.filter (· != "Init")).qsort (· < ·)).toList

/-- `imported_roots% `: the first name component of every module in scope, once each. -/
elab "imported_roots% " : term => do
  let roots := (← getEnv).header.moduleNames.map (·.getRoot.toString)
  let distinct := roots.foldl (fun seen root => if seen.contains root then seen else seen.push root) #[]
  return toExpr (distinct.qsort (· < ·)).toList

end AMDGPU.Shared
