source /tmp/lpi486.NFs9Ca/env
source .lake/stage.env
v=../.emad_verify
for f in "$@"; do
 args=("$v/$f.lean")
 case $f in Checks) args=(Checks.lean);; Replay) args=(--run Replay.lean);; esac
 t=$(date +%s%3N)
 lean -j1 -M4096 -DwarningAsError=true "${args[@]}" > "$v/$f.out" 2>&1
 echo "$f $? $(($(date +%s%3N)-t)) ms" |tee -a "$v/results"
done
