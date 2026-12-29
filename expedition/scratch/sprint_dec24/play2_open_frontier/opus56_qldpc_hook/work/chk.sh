#!/bin/bash
# chk.sh Mod... (dotted, relative to QldpcHook): compile in order when stale; independent modules separated by commas run together
R=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_hook; O=$R/work/ol; cd $R/deliverable
new=()
one(){ m=$1; s=QldpcHook/${m//.//}.lean; o=$O/QldpcHook/${m//.//}.olean; mkdir -p $(dirname $o); rm -f $o
 S=$SECONDS; LEAN_PATH=$O timeout 200 lean -DwarningAsError=false -DautoImplicit=false -Dlinter.unusedSectionVars=false -o $o -i ${o%.olean}.ilean $s > $R/work/log.$m 2>&1; r=$?; echo "== $m rc=$r $((SECONDS-S))s"; head -c 5000 $R/work/log.$m; return $r; }
stale=0
for g in "$@"; do pids=(); for m in ${g//,/ }; do s=QldpcHook/${m//.//}.lean; o=$O/QldpcHook/${m//.//}.olean
  if [ $stale = 0 ] && [ -e $o ] && [ $o -nt $s ]; then continue; fi
  new+=($m); one $m & pids+=($!); done
  [ ${#pids[@]} -gt 0 ] && stale=1; bad=0; for p in ${pids[@]}; do wait $p || bad=1; done; [ $bad = 0 ] || exit 1; done
[ ${#new[@]} = 0 ] && exit 0
mods=$(printf '`QldpcHook.%s, ' "${new[@]}"); mods="[${mods%, }]"
{ echo "import Lean"; for m in "${new[@]}"; do echo "import QldpcHook.$m"; done; sed "s/MODS/$mods/" $R/work/taint.tpl; } > $R/work/Taint.lean
LEAN_PATH=$O lean $R/work/Taint.lean
