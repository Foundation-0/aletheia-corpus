import Lean
import LubellMulticolour
open Lean Elab Command
def usesC (env : Environment) (c : Name) : CommandElabM Bool := do
  let ax ← liftCoreM (collectAxioms c)
  return ax.contains ``Classical.choice
#eval show CommandElabM Unit from do
  let env ← getEnv
  for m in [`LubellMulticolour.Upper,`LubellMulticolour.Lower,`LubellMulticolour.Gap,`LubellMulticolour.Middle,`LubellMulticolour.Exact,`LubellMulticolour.Values] do
    let some i := env.getModuleIdx? m | continue
    for c in env.header.moduleData[i.toNat]!.constNames do
      if ← usesC env c then
        let some ci := env.find? c | continue
        let v := match ci with | .thmInfo t => t.value | .defnInfo t => t.value | _ => ci.type
        let mut bad := #[]
        for u in v.getUsedConstants do
          if ← usesC env u then bad := bad.push u
        logInfo m!"{c}: {bad}"
