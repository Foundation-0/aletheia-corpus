import Lean
import LoxoRelVsRope
open Lean
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `LoxoRelVsRope | throwError "Missing module"
  let md := env.header.moduleData[idx.toNat]!
  for ci in md.constants do
    match ci with
    | .thmInfo t => IO.println s!"theorem {t.name}"
    | .axiomInfo a => throwError "Axiom in project: {a.name}"
    | _ => pure ()
