import TusiKashiSchurStiefel

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for (name, info) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let m := env.header.moduleNames[idx.toNat]!
    unless (`TusiKashiSchurStiefel).isPrefixOf m do continue
    let thm := (info matches .thmInfo _) && !name.isInternalDetail
    logInfo m!"{m}\t{name}\t{thm}"
