import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
# Fresh kernel replay of selected declarations

Run as a program with lean --run, passing comma-separated modules and theorem names.
The collector follows actual type and value expressions, including opaque
values and complete inductive groups. No cached axiom report is used.
The selected constants are replayed in an empty kernel environment using
the checker shipped with this Lean toolchain.
-/
open Lean

private def note (s : String) : IO Unit := do
  IO.println s
  (← IO.getStdout).flush

private def collectForReplay (env : Kernel.Environment) (roots : Array Name) :
    IO (Std.HashMap Name ConstantInfo) := do
  let mut names := roots
  let mut result : Std.HashMap Name ConstantInfo := {}
  let mut axioms : NameSet := {}
  while !names.isEmpty do
    let name := names.back!
    names := names.pop
    if result.contains name then continue
    let some ci := env.find? name | throw <| IO.userError s!"missing {name}"
    if ci.isUnsafe || ci.isPartial then
      throw <| IO.userError s!"non-total dependency {name}"
    result := result.insert name ci
    match ci with
    | .axiomInfo _ =>
      unless [`propext, `Classical.choice, `Quot.sound].contains name do
        throw <| IO.userError s!"additional axiom {name}"
      axioms := axioms.insert name
    | .inductInfo v => names := names ++ v.all.toArray
    | .ctorInfo v => names := names.push v.induct
    | .quotInfo _ => names := names.push `Eq
    | _ => pure ()
    for n in ci.getUsedConstantsAsSet do
      unless result.contains n do names := names.push n
    if result.size % 50000 == 0 then
      note s!"Visited {result.size} constants."
  note s!"Axioms in the proof closure: {axioms.toArray.qsort Name.lt}"
  return result

/-- withImportModules requires that no references to the mapped environment
escape. The callback here returns only Unit. -/
unsafe def main (args : List String) : IO Unit := do
  let module :: rest := args | throw <| IO.userError "supply a module name"
  if rest.isEmpty then throw <| IO.userError "supply at least one declaration"
  let roots := rest.toArray.map String.toName
  initSearchPath (← findSysroot)
  note s!"Importing {module} for {roots.size} target(s)."
  let imports : Array Import := (module.splitOn ",").toArray.map (fun s => {module := s.toName})
  Lean.withImportModules imports {} fun env => do
    for name in roots do
      let some (.thmInfo _) := env.toKernelEnv.find? name
        | throw <| IO.userError s!"theorem not found: {name}"
      note s!"Target: {name}"
    let selected ← collectForReplay env.toKernelEnv roots
    note s!"Replaying {selected.size} constants in an empty kernel environment."
    let verified ← (← mkEmptyEnvironment).toKernelEnv.replay selected
    for name in roots do
      let some (.thmInfo _) := verified.find? name
        | throw <| IO.userError s!"target was not rechecked: {name}"
    note "All targets present as theorems after fresh kernel replay."
