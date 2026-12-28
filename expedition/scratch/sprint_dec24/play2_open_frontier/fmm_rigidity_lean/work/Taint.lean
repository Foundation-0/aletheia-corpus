import FmmRigidity
import Lean
open Lean Elab Command

elab "#taint_frontier" : command => do
  let env ← getEnv
  let names : Array Name := env.constants.fold (init := #[]) fun acc n _ =>
    if (`FmmRigidity).isPrefixOf n then acc.push n else acc
  let mut seen : Std.HashMap Name Bool := {}
  let mut out : Array String := #[]
  for n in names do
    let some ci := env.find? n | continue
    for c in ci.getUsedConstantsAsSet.toList do
      if (`FmmRigidity).isPrefixOf c then continue
      let t ← match seen.get? c with
        | some b => pure b
        | none => do
          let axs ← collectAxioms c
          let b := axs.contains ``Classical.choice
          seen := seen.insert c b
          pure b
      if t then out := out.push s!"{n} -> {c}"
  logInfo m!"{String.intercalate "\n" out.toList}"

#taint_frontier
