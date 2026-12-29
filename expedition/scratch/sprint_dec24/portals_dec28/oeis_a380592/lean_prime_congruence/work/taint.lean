import Lean
import A380592Congruence
open Lean Elab Command
elab "#tainted" : command => do
  let env ← getEnv
  let mut n := 0
  let mut nt := 0
  for md in env.header.moduleData, mname in env.header.moduleNames do
   unless (`A380592Congruence).isPrefixOf mname do continue
   for i in md.constants do
    let c := i.name
    if !c.isInternal && i.isTheorem then nt := nt + 1
    let ax ← liftCoreM (collectAxioms c)
    n := n + 1
    if ax.any fun a => a != ``propext && a != ``Quot.sound then
      let used := i.getUsedConstantsAsSet.toList
      let mut bad := #[]
      for u in used do
        if (← liftCoreM (collectAxioms u)).contains ``Classical.choice then bad := bad.push u
      IO.println s!"TAINT {c} {ax} via {bad}"
  IO.println s!"constants {n}, named theorems {nt}"
#tainted
#print axioms A380592.prime_congruence
