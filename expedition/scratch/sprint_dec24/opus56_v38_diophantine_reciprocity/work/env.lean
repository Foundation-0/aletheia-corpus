import Lean
import DiophantineReciprocity
open Lean
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, c) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      let m := env.header.moduleNames[i.toNat]!
      if m.getRoot == `DiophantineReciprocity then
        if let .thmInfo _ := c then
          if !n.isInternal then names := names.push n
        if let .axiomInfo _ := c then logInfo m!"AXIOM {n}"
        if let .opaqueInfo _ := c then logInfo m!"OPAQUE {n}"
  IO.FS.writeFile "/tmp/dr_env_names.txt" ("\n".intercalate (names.toList.map toString))
