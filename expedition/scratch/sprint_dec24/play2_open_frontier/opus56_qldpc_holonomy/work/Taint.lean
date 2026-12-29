import Lean
import QldpcHolonomy.Twin
import QldpcHolonomy.TwinCover
import QldpcHolonomy.Summary
open Lean Elab Command in
elab "#tainted" : command => do
  let env ← getEnv
  let mut n := 0
  for m in ([`QldpcHolonomy.Twin, `QldpcHolonomy.TwinCover, `QldpcHolonomy.Summary] : List Name) do
    let some i := env.getModuleIdx? m | continue
    for c in (env.header.moduleData[i.toNat]!).constNames do
      n := n + 1
      let ax ← liftCoreM (collectAxioms c)
      if ax.any fun a => a != ``propext && a != ``Quot.sound then
        let some info := env.find? c | continue
        let mut bad := #[]
        for u in info.getUsedConstantsAsSet.toList do
          if (← liftCoreM (collectAxioms u)).any fun a => a != ``propext && a != ``Quot.sound then bad := bad.push u
        IO.println s!"TAINT {c} {ax} via {bad}"
  IO.println s!"checked {n} constants"
#tainted
