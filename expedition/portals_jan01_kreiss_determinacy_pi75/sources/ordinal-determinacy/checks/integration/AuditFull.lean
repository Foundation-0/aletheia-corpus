import Lean.Elab.Command

/- No axiom-summary cache. Each individual theorem gets an independent
walk through checked types and bodies. All project declarations, including
private and generated declarations, are walked again as groups. -/
open Lean Elab Command in
def fullAudit (prior mods : Array Name) (watch : Array Name) : CommandElabM Unit := do
  let env := (← getEnv).setExporting false
  let mut roots := #[]
  let mut fresh := #[]
  let mut worker := #[]
  let mut thms := #[]
  let mut included := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if #[`Tests, `tests, `ChecksExpanded].any (·.isPrefixOf mod) then
      throwError "imported test module {mod}"
    let localMod := mods.contains mod
    if localMod || prior.contains mod then
      if (`Goldberg).isPrefixOf mod then worker := worker ++ data.constNames
      logInfo m!"SOURCE {mod}"
      roots := roots ++ data.constNames
      if localMod then
        included := included.push mod
        fresh := fresh ++ data.constNames
        for n in data.constNames do
          let some i := env.checked.get.find? n | throwError "missing {n}"
          if let .thmInfo _ := i then
            logInfo m!"THEOREM {mod} {n}"
            if !n.isInternal && !(isPrivateName n) then
              logInfo m!"NAMED {mod} {n} {i.type.getForallArity}"
              logInfo m!"TYPE {n} : {i.type}"
              thms := thms.push n
  if roots.isEmpty || fresh.isEmpty || thms.isEmpty || included.size != mods.size then
    throwError "incomplete module set"
  if worker.size != 2298 then throwError "worker root count {worker.size}"
  let named := thms.push `VerificationMaster.result
  let walks := ((named.map fun n => (n,#[n])).push (`Worker,worker)).push (`Current,fresh)
  for (label,group) in walks.push (`Combined,roots) do
    let mut todo := group
    let mut seen : NameSet := {}
    let mut axioms : NameSet := {}
    while let some n := todo.back? do
      todo := todo.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some i := env.checked.get.find? n | throwError "missing {n}"
      todo := todo ++ i.type.getUsedConstants
      match i with
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .thmInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo d => todo := todo ++ d.ctors.toArray
      | .axiomInfo _ =>
        axioms := axioms.insert n
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
          throwError "unapproved axiom {n}"
      | _ => pure ()
    logInfo m!"CLOSURE {label} roots {group.size} visited {seen.size} axioms {axioms.toArray}"
    let deps := String.intercalate ", " <| (watch.filter (seen.contains ·)).toList.map toString
    logInfo m!"REACH {label} [{deps}]"
    if group.size == 1 then
      let some i := env.checked.get.find? label | throwError "missing {label}"
      liftTermElabM do
        withOptions (fun o => o.setBool `pp.all true) do
          logInfo m!"EXPLICIT {label} : {i.type}"
