import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Inspect kernel data without consulting cached axiom summaries.
Report the closure of each requested theorem and the whole local proof. -/
open Lean Elab Command in
def inspectGoldberg (targets : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut roots : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`Goldberg).isPrefixOf mod then
      logInfo m!"SOURCE {mod}"
      roots := roots ++ data.constNames
  if roots.isEmpty || targets.isEmpty then throwError "empty declaration scope"
  for n in targets do
    unless roots.contains n do throwError "target outside local scope {n}"
    let some (.thmInfo th) := env.checked.get.find? n | throwError "expected theorem {n}"
    logInfo m!"TARGET {n} : {th.type}"
  for group in (targets.map fun n => #[n]).push roots do
    let mut todo := group
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    while let some c := todo.back? do
      todo := todo.pop
      if seen.contains c then continue
      seen := seen.insert c
      let some info := env.checked.get.find? c | throwError "missing {c}"
      todo := todo ++ info.type.getUsedConstants
      match info with
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .thmInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | .axiomInfo _ =>
        axioms := axioms.insert c
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains c do
          throwError "unapproved axiom {c}"
      | _ => pure ()
    let label := if group.size == 1 then group[0]! else `Goldberg
    logInfo m!"Uncached dependency closure of {label}, {group.size} roots, {seen.size} visited. Axioms {axioms.toArray}."
