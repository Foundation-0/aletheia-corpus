import Lean
import ContextualityWignerMagic
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut priv : Nat := 0
  let mut free : Nat := 0
  let mut bad : List Name := []
  let mut all : List Name := []
  let mut names : List Name := []
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if m.getRoot == `ContextualityWignerMagic then
      for (c, i) in d.constNames.zip d.constants do
        let ax ← liftCoreM (collectAxioms c)
        for a in ax do
          unless all.contains a do all := a :: all
          unless [``propext, ``Classical.choice, ``Quot.sound].contains a do bad := c :: bad
        if i matches ConstantInfo.thmInfo _ then
          if isPrivateName c then priv := priv + 1
          else
            n := n + 1
            names := c :: names
            if ax.isEmpty then free := free + 1
  logInfo m!"public thm constants {n}, private {priv}, axiom-free {free}, axioms {all}, bad {bad}"
