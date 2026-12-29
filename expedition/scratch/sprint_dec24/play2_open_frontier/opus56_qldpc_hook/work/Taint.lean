import Lean
import QldpcHook.Subgroup
import QldpcHook.Balance
import QldpcHook.Circuit
import QldpcHook.Base.Twin
import QldpcHook.LiftedProduct
import QldpcHook.Hook
import QldpcHook.Base.TwinCover
import QldpcHook.Averaging
import QldpcHook.TwinChar
import QldpcHook.Bicycle
import QldpcHook.Collision
import QldpcHook.TwinHook
import QldpcHook.Tradeoff
open Lean Elab Command in
elab "#tainted" : command => do
  let env ← getEnv
  let mut n := 0
  for m in ([`QldpcHook.Subgroup, `QldpcHook.Balance, `QldpcHook.Circuit, `QldpcHook.Base.Twin, `QldpcHook.LiftedProduct, `QldpcHook.Hook, `QldpcHook.Base.TwinCover, `QldpcHook.Averaging, `QldpcHook.TwinChar, `QldpcHook.Bicycle, `QldpcHook.Collision, `QldpcHook.TwinHook, `QldpcHook.Tradeoff] : List Name) do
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
