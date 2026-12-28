import SimplicialTopology
import Lean
open Lean
def isBad (n : Name) : Bool := n.isInternalDetail
#eval show CoreM Unit from do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut nc := 0
  let mut bad : Array Name := #[]
  let mut axs : NameSet := {}
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    if m.getRoot != `SimplicialTopology then continue
    nc := nc + 1
    if ci matches .axiomInfo _ then bad := bad.push n
    let a ← Lean.collectAxioms n
    for x in a do axs := axs.insert x
    if ci matches .thmInfo _ then
      if !n.isInternalDetail && !isPrivateName n then names := names.push n
  let sorted := names.qsort (fun a b => a.toString < b.toString)
  IO.FS.writeFile "../../work/names.txt" ("\n".intercalate (sorted.toList.map toString))
  IO.println s!"constants {nc} theorems {sorted.size} axiomdecls {bad} axioms {axs.toList}"
