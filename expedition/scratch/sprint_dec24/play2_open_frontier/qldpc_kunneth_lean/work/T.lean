import Lean
open Lean Elab Command
/-- list constants of a module depending on Classical.choice -/
elab "#tainted" m:ident : command => do
  let env ← getEnv
  let some idx := env.getModuleIdx? m.getId | throwError "no module"
  for n in env.header.moduleData[idx.toNat]!.constNames do
    let ax ← collectAxioms n
    if ax.contains ``Classical.choice || ax.contains ``sorryAx then
      let ci := env.find? n
      let mut bad := #[]
      for c in (ci.map (·.getUsedConstantsAsSet.toList)).getD [] do
        if (← collectAxioms c).contains ``Classical.choice then bad := bad.push c
      logInfo m!"{n}: {bad}"
#tainted QldpcKunneth.Instances
