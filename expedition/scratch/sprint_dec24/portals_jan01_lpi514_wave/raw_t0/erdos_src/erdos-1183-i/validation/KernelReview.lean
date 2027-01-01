import Lean.CoreM
import Lean.Replay

/-!
A standalone checker for the proof. Run with --run and a target module
followed by one or more theorems. Reads the local dependency closure from
the compiled objects. Only the external dependencies are imported into the
initial kernel environment. Reconstructs all local safe declarations with
Lean.Kernel.Environment.replay. This file is never imported by the proof.
-/
open Lean

namespace Review

structure Graph where
  seen : NameSet := {}
  external : NameSet := {}
  blocks : Array (Name × ModuleData × CompactedRegion) := #[]

partial def gather (m : Name) : StateT Graph IO Unit := do
  if (← get).seen.contains m then return
  modify fun g => { g with seen := g.seen.insert m }
  unless (`Erdos1183).isPrefixOf m do
    unless (`Mathlib).isPrefixOf m || (`Init).isPrefixOf m || (`Lean).isPrefixOf m ||
        (`Std).isPrefixOf m do
      throw <| IO.userError s!"Unexpected external dependency {m}"
    modify fun g => { g with external := g.external.insert m }
    return
  let path ← findOLean m
  let (md,region) ← readModuleData path
  if md.isModule then throw <| IO.userError s!"Multiple object parts are unsupported for {m}"
  for dep in md.imports do
    gather dep.module
  modify fun g => { g with blocks := g.blocks.push (m,md,region) }

def check (g : Graph) (targets : List Name) : IO Unit := do
  let mods : Array Import := g.external.toList.toArray.map fun m => {module := m}
  IO.println s!"Reading {mods.size} external imports before replaying {g.blocks.size} proof modules"
  let root ← Lean.importModules mods {} 0 (loadExts := false)
  let mut k := root.toKernelEnv
  for name in targets do
    if (k.find? name).isSome then
      throw <| IO.userError s!"Theorem already present in imported environment {name}"
  let mut total := 0
  let mut helpers := 0
  let mut count := 0
  for (m,md,_) in g.blocks do
    let mut adds : Std.HashMap Name ConstantInfo := {}
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial then
        helpers := helpers+1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Local axiom {ci.name} in {m}"
      if ci.getUsedConstantsAsSet.contains `sorryAx then
        throw <| IO.userError s!"Admission in {m} at {ci.name}"
      adds := adds.insert ci.name ci
    try
      k ← k.replay adds
    catch ex =>
      throw <| IO.userError s!"Kernel replay failed in {m}: {ex}"
    total := total + adds.size
    count := count + 1
    if count % 50 == 0 then IO.println s!"Replayed {count}/{g.blocks.size} modules, through {m}"
  for name in targets do
    let some (.thmInfo _) := k.find? name
      | throw <| IO.userError s!"Missing theorem after kernel replay {name}"
    IO.println s!"Reconstructed theorem {name}"
  IO.println s!"PASS for {count} modules with {total} safe declaration entries. Unsafe or partial compiler helpers skipped by replay: {helpers}"

end Review

def main (args : List String) : IO Unit := do
  let m::names := args | throw <| IO.userError "Expected a module and theorem name"
  if names.isEmpty then throw <| IO.userError "Missing theorem name"
  initSearchPath (← findSysroot)
  let (_, graph) ← (Review.gather m.toName).run {}
  Review.check graph (names.map String.toName)
