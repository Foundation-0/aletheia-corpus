import Lean
import TcoreRank
open Lean Elab Command

elab "#taint " id:ident : command => do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := #[id.getId]
  let mut out : NameSet := {}
  while todo.size > 0 do
    let x := todo.back!
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    let some ci := env.find? x | continue
    for d in ci.getUsedConstantsAsSet.toArray do
      let axs ← liftCoreM <| collectAxioms d
      if axs.contains ``Classical.choice then
        if (`TcoreRank).isPrefixOf d then todo := todo.push d
        else out := out.insert d
  logInfo m!"{out.toList}"





#taint TcoreRank.dyadic16_odd
#print axioms List.any
#print axioms bne
#print axioms Int.emod
#print axioms instBEqOfDecidableEq
