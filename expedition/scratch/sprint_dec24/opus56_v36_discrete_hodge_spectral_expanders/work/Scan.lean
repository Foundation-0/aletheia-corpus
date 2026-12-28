import Lean
import DiscreteHodgeExpanders
open Lean
run_cmd do
  let env ← getEnv
  let mut bad := #[]; let mut cnt : Nat := 0; let mut all : NameSet := {}
  for (n, _) in env.constants.toList do
    if let some i := env.getModuleIdxFor? n then
      if (env.header.moduleNames[i.toNat]!).getRoot == `DiscreteHodgeExpanders then
        cnt := cnt + 1
        let ax ← Elab.Command.liftCoreM (collectAxioms n)
        for a in ax do all := all.insert a
        if ax.any (fun a => a != ``propext && a != ``Classical.choice && a != ``Quot.sound) then bad := bad.push n
  logInfo m!"{cnt} constants, axioms {all.toList}, bad {bad}"
