import Lean
open Lean
unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let m :: ns := args | return 1
  let env ← importModules #[{module := m.toName}] {}
  let some i := env.header.moduleNames.idxOf? m.toName | return 1
  let d := env.header.moduleData[i]!
  for n in ns do for c in d.constants do
    if (c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).any (·.toString == n) then
      IO.println s!"{n} <- {c.name} range={(declRangeExt.find? (level := .server) env c.name).isSome}"
  return 0
