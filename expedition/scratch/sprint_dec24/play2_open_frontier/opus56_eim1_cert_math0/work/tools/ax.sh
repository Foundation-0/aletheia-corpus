#!/bin/bash
# usage: ax.sh Module file : list axioms of every theorem/def in namespace
cd "$(dirname "$0")/../../deliverable/lean"
{ echo "import Lean"; for m in "$@"; do echo "import Eim1Cert.$m"; done
cat <<'L'
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let consts := env.constants.fold (fun a n c => a.push (n,c)) #[]
  let mut good : Nat := 0
  let mut bad : Array Name := #[]
  for (n, ci) in consts do
    if (`Eim1).isPrefixOf n && !n.isInternalDetail then
      let ax ← liftCoreM (collectAxioms n)
      if ax.contains ``Classical.choice || ax.contains ``sorryAx then bad := bad.push n
      else if (match ci with | .thmInfo _ => true | _ => false) then good := good + 1
  logInfo m!"clean theorems: {good}; tainted {bad.size}: {bad}"
L
} > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/work/tmp/axq_$$.lean; timeout 100 lake env lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/work/tmp/axq_$$.lean; rm [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/work/tmp/axq_$$.lean
