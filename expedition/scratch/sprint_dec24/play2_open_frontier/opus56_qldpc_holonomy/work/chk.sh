#!/bin/bash
# chk.sh Mod...: incremental, in order; recompiles from the first stale module on, then taint-scans the new ones
R=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy
O=$R/work/ol; mkdir -p $O/QldpcHolonomy; cd $R/deliverable; stale=0; new=()
for m in "$@"; do
 s=QldpcHolonomy/$m.lean; o=$O/QldpcHolonomy/$m.olean
 if [ $stale = 0 ] && [ -e $o ] && [ $o -nt $s ]; then continue; fi
 stale=1; new+=($m); rm -f $o
 echo "== $m"; LEAN_PATH=$O timeout 100 lean -DwarningAsError=false -DautoImplicit=false -Dlinter.unusedSectionVars=false -o $o -i $O/QldpcHolonomy/$m.ilean $s || exit 1
done
[ ${#new[@]} = 0 ] && exit 0
mods=$(printf '`QldpcHolonomy.%s, ' "${new[@]}"); mods="[${mods%, }]"
{ echo "import Lean"; for m in "${new[@]}"; do echo "import QldpcHolonomy.$m"; done; cat <<L
open Lean Elab Command in
elab "#tainted" : command => do
  let env ← getEnv
  let mut n := 0
  for m in ($mods : List Name) do
    let some i := env.getModuleIdx? m | continue
    for c in (env.header.moduleData[i.toNat]!).constNames do
      n := n + 1
      let ax ← liftCoreM (collectAxioms c)
      if ax.any fun a => a != \`\`propext && a != \`\`Quot.sound then
        let some info := env.find? c | continue
        let mut bad := #[]
        for u in info.getUsedConstantsAsSet.toList do
          if (← liftCoreM (collectAxioms u)).any fun a => a != \`\`propext && a != \`\`Quot.sound then bad := bad.push u
        IO.println s!"TAINT {c} {ax} via {bad}"
  IO.println s!"checked {n} constants"
#tainted
L
} > $R/work/Taint.lean
LEAN_PATH=$O lean $R/work/Taint.lean
