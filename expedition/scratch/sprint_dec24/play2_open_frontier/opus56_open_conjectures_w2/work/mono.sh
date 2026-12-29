#!/bin/bash
# join all modules in order and check them once, with taint report
W=$(dirname "$0"); D=$W/../deliverable/CycleWilf; M=$W/Mono.lean
{ echo 'import Lean'; for f in Defs Orbit Count Mirror Bijection Main; do grep -v '^import' $D/$f.lean; done
cat <<'L'
open Lean Elab Command in
elab "#tainted" : command => do
  let env ← getEnv
  for (c, i) in env.constants.map₂.toList do
    let ax ← liftCoreM (collectAxioms c)
    if ax.any fun a => a != ``propext && a != ``Quot.sound then
      let mut bad := #[]
      for u in i.getUsedConstantsAsSet.toList do
        if (← liftCoreM (collectAxioms u)).contains ``Classical.choice then bad := bad.push u
      IO.println s!"TAINT {c} {ax} via {bad}"
#tainted
#print axioms CycleWilf.nontrivial_equivalence
L
} > $M
cd $D/.. && lean $M
